module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of Hamming
   Balls", arXiv:2411.01496, https://arxiv.org/abs/2411.01496. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import PaperLib.Order.UpperLower.CompactPoset
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FinCases

/-!
# Poset Rank, Unit Flows, LYM Posets, and Kleitman's Theorem

Formalization of Section 1 of Kada Williams, "The Width of Hamming Balls" (`arXiv:2411.01496`):
rank functions and rank layers on finite posets, poset width (`Order.antichainWidth`) and largest
layer size, unit flows, LYM and Sperner posets, Sperner's theorem and the YMBL inequality for the
Boolean lattice via the symmetric-group action on a maximal chain, and Kleitman's theorem
characterizing LYM posets via the two-layer LYM / normalized matching property and bipartite
couplings.

## Main declarations

- `Papers.arxiv_2411_01496.posetRank`, `Papers.arxiv_2411_01496.rankLayer`,
  `Papers.arxiv_2411_01496.layerSize`, `Papers.arxiv_2411_01496.rankHeight`,
  `Papers.arxiv_2411_01496.maxLayerSize`, `Papers.arxiv_2411_01496.posetWidth`,
  `Papers.arxiv_2411_01496.maxLayerSize_le_posetWidth`: rank function, layers, height, largest
  layer size, poset width, and order-isomorphism invariance.
- `Papers.arxiv_2411_01496.IsUnitFlow`, `Papers.arxiv_2411_01496.IsLYMPoset`,
  `Papers.arxiv_2411_01496.IsSpernerPoset`, `Papers.arxiv_2411_01496.IsUnitFlow.isLYMPoset`,
  `Papers.arxiv_2411_01496.IsLYMPoset.isSpernerPoset`: unit flows, LYM posets, and Sperner
  posets.
- `Papers.arxiv_2411_01496.ymbl_finset_unitFlow`,
  `Papers.arxiv_2411_01496.ymbl_finset_isLYMPoset`,
  `Papers.arxiv_2411_01496.sperner_finset`,
  `Papers.arxiv_2411_01496.posetWidth_finset`: YMBL inequality and Sperner's theorem for
  `Finset α`.
- `Papers.arxiv_2411_01496.HasTwoLayerLYM`,
  `Papers.arxiv_2411_01496.hasTwoLayerLYM_of_couplings`,
  `Papers.arxiv_2411_01496.exists_nat_coupling_of_twoLayerLYM`,
  `Papers.arxiv_2411_01496.isUnitFlow_of_twoLayerLYM`,
  `Papers.arxiv_2411_01496.isLYMPoset_iff_hasTwoLayerLYM`,
  `Papers.arxiv_2411_01496.isLYMPoset_iff_exists_isUnitFlow`: Kleitman's theorem and
  bipartite-coupling bridges.

## Source correspondence

- `main.tex`, Section 1 (Introduction):
  - Rank function and layers: `posetRank`, `rankLayer`, `layerSize`, `isAntichain_rankLayer`.
  - Width and largest layer (Definition 1, observation $w(P) \ge \ell(P)$): `posetWidth`,
    `maxLayerSize`, `maxLayerSize_le_posetWidth`.
  - Sperner's theorem (Theorem 2): `sperner_finset`, `posetWidth_finset`.
  - Unit flow and LYM posets (Definitions 3 and 4): `IsUnitFlow`, `IsLYMPoset`,
    `IsUnitFlow.isLYMPoset`, `IsLYMPoset.isSpernerPoset`.
  - YMBL theorem (Theorem 5): `ymbl_finset_unitFlow`,
    `ymbl_finset_isLYMPoset`.
  - Kleitman's theorem (Proposition 6): `HasTwoLayerLYM`,
    `hasTwoLayerLYM_of_couplings`, `exists_nat_coupling_of_twoLayerLYM`,
    `isUnitFlow_of_twoLayerLYM`, `isLYMPoset_of_twoLayerLYM`,
    `isLYMPoset_iff_hasTwoLayerLYM`, `isLYMPoset_iff_exists_isUnitFlow`.
-/

@[expose] public section

namespace Papers.arxiv_2411_01496

/-! ### Rank function and layers -/

section RankAndLayers

variable {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]

/-- The rank `r(x)` of an element `x` in a finite partial order `P`: `0` if `{y : P | y < x}` is
empty, and `max {r(y) | y < x} + 1` otherwise. -/
noncomputable def posetRank (x : P) : ℕ :=
  WellFounded.fix (C := fun _ ↦ ℕ) (Finite.to_wellFoundedLT (α := P))
    (fun y rec ↦ by
      classical
      exact if _ : ∃ z : P, z < y then
        sSup {n : ℕ | ∃ z : P, ∃ hz : z < y, rec z hz = n} + 1
      else 0)
    x

/-- Unfolding identity for `posetRank`. -/
theorem posetRank_def (x : P) [Decidable (∃ y : P, y < x)] :
    posetRank x =
      if ∃ y : P, y < x then
        sSup {n : ℕ | ∃ y : P, y < x ∧ posetRank y = n} + 1
      else 0 := by
  classical
  rw [posetRank, WellFounded.fix_eq]
  simp only [posetRank, exists_prop]
  split_ifs with h <;> simp

/-- If no element of `P` lies strictly below `x`, then `posetRank x = 0`. -/
theorem posetRank_eq_zero_of_not_lt {x : P} (h : ∀ y : P, ¬ y < x) : posetRank x = 0 := by
  classical
  rw [posetRank_def x, ite_eq_right_iff.mpr fun ⟨y, hy⟩ ↦ False.elim (h y hy)]

/-- If some element lies strictly below `x`, then `posetRank x` is the successor of the supremum
of ranks strictly below `x`. -/
theorem posetRank_eq_sSup_add_one {x : P} (h : ∃ y : P, y < x) :
    posetRank x = sSup {n : ℕ | ∃ y : P, y < x ∧ posetRank y = n} + 1 := by
  classical
  rw [posetRank_def x, ite_eq_left_iff.mpr fun hno ↦ False.elim (hno h)]

private lemma posetRank_set_bddAbove (x : P) :
    BddAbove {n : ℕ | ∃ y : P, y < x ∧ posetRank y = n} := by
  classical
  exact ⟨Finset.univ.sup (posetRank (P := P)), fun _ ⟨y, _, hy⟩ ↦
    hy ▸ Finset.le_sup (f := posetRank (P := P)) (Finset.mem_univ y)⟩

/-- `posetRank x = 0` holds if and only if no element of `P` lies strictly below `x`. -/
theorem posetRank_eq_zero_iff {x : P} : posetRank x = 0 ↔ ∀ y : P, ¬ y < x := by
  refine ⟨fun h0 y hy ↦ ?_, posetRank_eq_zero_of_not_lt⟩
  rw [posetRank_eq_sSup_add_one ⟨y, hy⟩] at h0; omega

/-- `posetRank x = 0` holds if and only if `x` is minimal in `P`. -/
theorem posetRank_eq_zero_iff_isMin {x : P} : posetRank x = 0 ↔ IsMin x := by
  rw [posetRank_eq_zero_iff]
  exact ⟨fun h y hyx ↦ (eq_or_lt_of_le hyx).elim (fun hxy ↦ hxy.symm.le) (fun hlt ↦ (h y hlt).elim),
    fun hmin y hyx ↦ not_lt_of_ge (hmin hyx.le) hyx⟩

/-- Finset-supremum formula for `posetRank x` matching `0` for minimal elements and
`(Finset.univ.filter (· < x)).sup posetRank + 1` otherwise. -/
theorem posetRank_eq_sup (x : P) [DecidablePred (· < x)] :
    posetRank x =
      if (Finset.univ.filter (· < x)).Nonempty then
        (Finset.univ.filter (· < x)).sup posetRank + 1
      else 0 := by
  by_cases h : (Finset.univ.filter (· < x)).Nonempty
  · obtain ⟨y₀, hy₀⟩ := h
    have hy₀lt : y₀ < x := (Finset.mem_filter.mp hy₀).2
    rw [posetRank_eq_sSup_add_one ⟨y₀, hy₀lt⟩,
      ite_eq_left_iff.mpr fun hno ↦ False.elim (hno ⟨y₀, hy₀⟩)]
    congr 1
    refine le_antisymm (csSup_le ⟨posetRank y₀, y₀, hy₀lt, rfl⟩ ?_) (Finset.sup_le ?_)
    · rintro n ⟨y, hy, rfl⟩
      exact Finset.le_sup (f := posetRank) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
    · exact fun y hy ↦ le_csSup (posetRank_set_bddAbove x) ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩
  · have hno : ∀ y : P, ¬ y < x := fun y hy ↦ h ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    rw [posetRank_eq_zero_of_not_lt hno, ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]

/-- For a non-minimal element `x`, `posetRank x = (Finset.univ.filter (· < x)).sup posetRank + 1`.
-/
theorem posetRank_eq_sup_add_one {x : P} [DecidablePred (· < x)] (hx : ∃ y : P, y < x) :
    posetRank x = (Finset.univ.filter (· < x)).sup posetRank + 1 := by
  rw [posetRank_eq_sup, ite_eq_left_iff.mpr]
  intro hno; obtain ⟨y, hy⟩ := hx
  exact False.elim (hno ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩)

/-- `posetRank` is strictly monotone on `P`: `y < x` implies `posetRank y < posetRank x`. -/
theorem posetRank_strictMono : StrictMono (posetRank (P := P)) := fun y x hyx ↦ by
  rw [posetRank_eq_sSup_add_one ⟨y, hyx⟩]
  have hle := le_csSup (posetRank_set_bddAbove x) ⟨y, hyx, rfl⟩
  omega

/-- `posetRank` is monotone on `P`: `y ≤ x` implies `posetRank y ≤ posetRank x`. -/
theorem posetRank_monotone : Monotone (posetRank (P := P)) :=
  posetRank_strictMono.monotone

/-- Every element of positive rank covers an element of rank one smaller. -/
theorem exists_covBy_posetRank_add_one {x : P} (hx : 0 < posetRank x) :
    ∃ y : P, y ⋖ x ∧ posetRank y + 1 = posetRank x := by
  have hex : ∃ y : P, y < x := by
    by_contra hno; push Not at hno
    have h0 := posetRank_eq_zero_iff.mpr hno; omega
  obtain ⟨y₀, hy₀⟩ := hex
  obtain ⟨y, hyx, hyrank⟩ := Nat.sSup_mem
    (s := {n : ℕ | ∃ y : P, y < x ∧ posetRank y = n})
    ⟨posetRank y₀, y₀, hy₀, rfl⟩ (posetRank_set_bddAbove x)
  have hrank : posetRank y + 1 = posetRank x := by
    rw [posetRank_eq_sSup_add_one ⟨y₀, hy₀⟩, hyrank]
  refine ⟨y, ⟨hyx, fun z hyz hzx ↦ ?_⟩, hrank⟩
  have h1 := posetRank_strictMono hyz; have h2 := posetRank_strictMono hzx; omega

/-- If `k < posetRank x`, then there exists `y < x` with `posetRank y = k`. -/
theorem exists_lt_posetRank_eq : ∀ {x : P} {k : ℕ}, k < posetRank x →
    ∃ y : P, y < x ∧ posetRank y = k := by
  intro x
  induction x using (Finite.to_wellFoundedLT (α := P)).induction with
  | ind x ih =>
    intro k hk
    have hpos : 0 < posetRank x := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    obtain ⟨y, hycov, hyrank⟩ := exists_covBy_posetRank_add_one hpos
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hyrank ▸ hk)) with hlt | rfl
    · obtain ⟨z, hzy, hzrank⟩ := ih y hycov.lt hlt
      exact ⟨z, hzy.trans hycov.lt, hzrank⟩
    · exact ⟨y, hycov.lt, rfl⟩

/-- The rank of every element in `P` is strictly less than `Fintype.card P`. -/
theorem posetRank_lt_card (x : P) : posetRank x < Fintype.card P := by
  classical
  let f : Fin (posetRank x + 1) → P := fun i ↦
    if hi : i.1 < posetRank x then (exists_lt_posetRank_eq hi).choose else x
  have hf_rank : ∀ i : Fin (posetRank x + 1), posetRank (f i) = i.1 := fun i ↦ by
    dsimp only [f]
    split_ifs with hi
    · exact (exists_lt_posetRank_eq hi).choose_spec.2
    · omega
  have hinj : Function.Injective f := fun i j hij ↦ by
    have h := congrArg posetRank hij; rw [hf_rank i, hf_rank j] at h; exact Fin.ext h
  simpa using Fintype.card_le_of_injective f hinj

/-- Uniqueness of `posetRank` on graded posets: if `r : P → ℕ` vanishes on minimal elements and
increments by `1` across every covering relation, then `posetRank x = r x` for all `x`. -/
theorem posetRank_eq_of_graded (r : P → ℕ) (hmin : ∀ x : P, IsMin x → r x = 0)
    (hcov : ∀ x y : P, x ⋖ y → r y = r x + 1) : ∀ x : P, posetRank x = r x := by
  have hlt_le : ∀ x y : P, x < y → r x + 1 ≤ r y := by
    intro x y
    induction y using (Finite.to_wellFoundedLT (α := P)).induction generalizing x with
    | ind y ih =>
      intro hxy
      by_cases hcov_xy : x ⋖ y
      · rw [hcov x y hcov_xy]
      · have hnot : ¬ (∀ z : P, x < z → ¬ z < y) := fun h ↦ hcov_xy ⟨hxy, h⟩
        push Not at hnot
        obtain ⟨z, hxz, hzy⟩ := hnot
        obtain ⟨w, hw⟩ :=
          exists_maximal_of_wellFoundedGT (fun w : P ↦ x < w ∧ w < y) ⟨z, hxz, hzy⟩
        have hwcov : w ⋖ y := ⟨hw.1.2, fun u hwu huy ↦
          not_lt_of_ge (hw.2 ⟨hw.1.1.trans hwu, huy⟩ hwu.le) hwu⟩
        have hxw_le := ih w hwcov.lt x hw.1.1
        rw [hcov w y hwcov]; omega
  intro x
  induction x using (Finite.to_wellFoundedLT (α := P)).induction with
  | ind x ih =>
    by_cases hxmin : IsMin x
    · rw [posetRank_eq_zero_iff_isMin.mpr hxmin, hmin x hxmin]
    · have hex : ∃ y : P, y < x := by
        by_contra hno; push Not at hno
        exact hxmin (posetRank_eq_zero_iff_isMin.mp (posetRank_eq_zero_iff.mpr hno))
      have hle1 : posetRank x ≤ r x := by
        rw [posetRank_eq_sSup_add_one hex]
        obtain ⟨y₀, hy₀⟩ := hex
        have hcs : sSup {n : ℕ | ∃ y : P, y < x ∧ posetRank y = n} ≤ r x - 1 := by
          refine csSup_le ⟨posetRank y₀, y₀, hy₀, rfl⟩ ?_
          rintro n ⟨y, hyx, rfl⟩
          rw [ih y hyx]; have hlt := hlt_le y x hyx; omega
        have hr_pos : 1 ≤ r x := Nat.le_trans (Nat.le_add_left 1 _) (hlt_le y₀ x hy₀)
        omega
      have hle2 : r x ≤ posetRank x := by
        obtain ⟨w, hw⟩ := exists_maximal_of_wellFoundedGT (fun w : P ↦ w < x) hex
        have hwcov : w ⋖ x := ⟨hw.1, fun u hwu hux ↦ not_lt_of_ge (hw.2 hux hwu.le) hwu⟩
        rw [hcov w x hwcov, ← ih w hw.1]; exact posetRank_strictMono hwcov.lt
      exact le_antisymm hle1 hle2

variable (P) in
/-- The `k`-th rank layer `P_k = {x : P | posetRank x = k}` of a finite partial order `P`. -/
noncomputable def rankLayer (k : ℕ) : Finset P :=
  Finset.univ.filter (fun x : P ↦ posetRank x = k)

variable (P) in
/-- Definitional characterization of `rankLayer`. -/
theorem rankLayer_def (k : ℕ) :
    rankLayer P k = Finset.univ.filter (fun x : P ↦ posetRank x = k) := rfl

/-- Membership characterization of `rankLayer`. -/
@[simp, grind =] lemma mem_rankLayer_iff {k : ℕ} {x : P} :
    x ∈ rankLayer P k ↔ posetRank x = k := by
  simp [rankLayer_def]

variable (P) in
/-- The size `|P_k|` of the `k`-th rank layer of `P`. -/
noncomputable def layerSize (k : ℕ) : ℕ := (rankLayer P k).card

variable (P) in
/-- Definitional characterization of `layerSize`. -/
theorem layerSize_def (k : ℕ) : layerSize P k = (rankLayer P k).card := rfl

/-- Cardinality of the subtype `{x : P // posetRank x = k}` equals `layerSize P k`. -/
theorem fintype_card_subtype_posetRank_eq (k : ℕ) :
    Fintype.card {x : P // posetRank x = k} = layerSize P k := by
  rw [layerSize_def, rankLayer_def, Fintype.card_subtype]

/-- Every element `x : P` witnesses positivity of the size of its own rank layer. -/
theorem layerSize_pos (x : P) : 0 < layerSize P (posetRank x) := by
  rw [layerSize_def, Finset.card_pos]; exact ⟨x, mem_rankLayer_iff.mpr rfl⟩

/-- `0 < layerSize P k` holds if and only if `rankLayer P k` is nonempty. -/
theorem layerSize_pos_iff_nonempty {k : ℕ} :
    0 < layerSize P k ↔ (rankLayer P k).Nonempty := by
  rw [layerSize_def, Finset.card_pos]

/-- `layerSize P k = 0` for all `k ≥ Fintype.card P`. -/
theorem layerSize_eq_zero_of_card_le {k : ℕ} (hk : Fintype.card P ≤ k) : layerSize P k = 0 := by
  rw [layerSize_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx; have hlt := posetRank_lt_card x; rw [mem_rankLayer_iff] at hx; omega

variable (P) in
/-- Every rank layer `rankLayer P k` is an antichain. -/
theorem isAntichain_rankLayer (k : ℕ) : IsAntichain (· ≤ ·) (rankLayer P k : Set P) := by
  intro x hx y hy hne hxy
  rw [Finset.mem_coe, mem_rankLayer_iff] at hx hy
  have hlt := posetRank_strictMono (lt_of_le_of_ne hxy hne); omega

variable (P) in
/-- The maximum rank `h = max {posetRank x | x : P}` of a finite partial order `P` (`0` if `P` is
empty). -/
noncomputable def rankHeight : ℕ := Finset.univ.sup (posetRank (P := P))

variable (P) in
/-- Definitional characterization of `rankHeight`. -/
theorem rankHeight_def : rankHeight P = Finset.univ.sup (posetRank (P := P)) := rfl

/-- Every element's rank is at most `rankHeight P`. -/
theorem posetRank_le_rankHeight (x : P) : posetRank x ≤ rankHeight P :=
  Finset.le_sup (f := posetRank (P := P)) (Finset.mem_univ x)

/-- In a nonempty finite partial order, `rankHeight P < Fintype.card P`. -/
theorem rankHeight_lt_card [Nonempty P] : rankHeight P < Fintype.card P := by
  obtain ⟨x, _, hxmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset P) Finset.univ_nonempty
    (posetRank (P := P))
  rw [rankHeight_def, hxmax]; exact posetRank_lt_card x

/-- In a nonempty finite partial order, every rank `k ≤ rankHeight P` is attained. -/
theorem exists_posetRank_eq_of_le_rankHeight [Nonempty P] {k : ℕ} (hk : k ≤ rankHeight P) :
    ∃ x : P, posetRank x = k := by
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset P) Finset.univ_nonempty
    (posetRank (P := P))
  rw [rankHeight_def, hm] at hk
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · obtain ⟨y, _, hy⟩ := exists_lt_posetRank_eq hlt; exact ⟨y, hy⟩
  · exact ⟨m, rfl⟩

/-- In a nonempty finite partial order, every rank layer `k ≤ rankHeight P` is nonempty. -/
theorem rankLayer_nonempty_of_le_rankHeight [Nonempty P] {k : ℕ} (hk : k ≤ rankHeight P) :
    (rankLayer P k).Nonempty := by
  obtain ⟨x, hx⟩ := exists_posetRank_eq_of_le_rankHeight hk
  exact ⟨x, mem_rankLayer_iff.mpr hx⟩

/-- In a nonempty finite partial order, `0 < layerSize P k ↔ k ≤ rankHeight P`. -/
theorem layerSize_pos_iff_le_rankHeight [Nonempty P] {k : ℕ} :
    0 < layerSize P k ↔ k ≤ rankHeight P :=
  ⟨fun h ↦ let ⟨x, hx⟩ := layerSize_pos_iff_nonempty.mp h
      (mem_rankLayer_iff.mp hx) ▸ posetRank_le_rankHeight x,
    fun hk ↦ layerSize_pos_iff_nonempty.mpr (rankLayer_nonempty_of_le_rankHeight hk)⟩

/-- In a nonempty finite partial order, `layerSize P k = 0 ↔ rankHeight P < k`. -/
theorem layerSize_eq_zero_iff_rankHeight_lt [Nonempty P] {k : ℕ} :
    layerSize P k = 0 ↔ rankHeight P < k := by
  rw [← not_iff_not, not_lt, ← layerSize_pos_iff_le_rankHeight, Nat.pos_iff_ne_zero]

variable (P) in
/-- The size `ℓ(P)` of the largest rank layer of `P`. -/
noncomputable def maxLayerSize : ℕ :=
  (Finset.range (Fintype.card P + 1)).sup (layerSize P)

variable (P) in
/-- Definitional characterization of `maxLayerSize`. -/
theorem maxLayerSize_def :
    maxLayerSize P = (Finset.range (Fintype.card P + 1)).sup (layerSize P) := rfl

/-- Every rank layer has size at most `maxLayerSize P`. -/
theorem layerSize_le_maxLayerSize (k : ℕ) : layerSize P k ≤ maxLayerSize P := by
  by_cases hk : k < Fintype.card P + 1
  · exact Finset.le_sup (f := layerSize P) (Finset.mem_range.mpr hk)
  · rw [layerSize_eq_zero_of_card_le (by omega)]; exact Nat.zero_le _

variable (P) in
/-- `maxLayerSize P` equals the supremum of `layerSize P (posetRank x)` over `x : P`. -/
theorem maxLayerSize_eq_sup_univ :
    maxLayerSize P = Finset.univ.sup (fun x : P ↦ layerSize P (posetRank x)) := by
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_)
    (Finset.sup_le fun x _ ↦ layerSize_le_maxLayerSize (posetRank x))
  by_cases hne : (rankLayer P k).Nonempty
  · obtain ⟨x, hx⟩ := hne; rw [← mem_rankLayer_iff.mp hx]
    exact Finset.le_sup (f := fun x : P ↦ layerSize P (posetRank x)) (Finset.mem_univ x)
  · rw [layerSize_def, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]
    exact Nat.zero_le _

variable (P) in
/-- `maxLayerSize P` equals the supremum of `layerSize P k` over `k ≤ rankHeight P`. -/
theorem maxLayerSize_eq_sup_range_rankHeight :
    maxLayerSize P = (Finset.range (rankHeight P + 1)).sup (layerSize P) := by
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_)
    (Finset.sup_le fun k _ ↦ layerSize_le_maxLayerSize k)
  by_cases hk : k ≤ rankHeight P
  · exact Finset.le_sup (f := layerSize P) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · have h0 : layerSize P k = 0 := by
      rw [layerSize_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; rw [mem_rankLayer_iff] at hx; have := posetRank_le_rankHeight x; omega
    rw [h0]; exact Nat.zero_le _

variable (P) in
/-- Some rank `k : ℕ` attains `layerSize P k = maxLayerSize P`. -/
theorem exists_layerSize_eq_maxLayerSize : ∃ k : ℕ, layerSize P k = maxLayerSize P := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (Finset.range (Fintype.card P + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (layerSize P)
  exact ⟨k, hk.symm⟩

variable (P) in
/-- The width `w(P)` of a finite partial order `P`, defined as `Order.antichainWidth P`. -/
noncomputable def posetWidth : ℕ := Order.antichainWidth P

variable (P) in
/-- Definitional characterization of `posetWidth`. -/
theorem posetWidth_def : posetWidth P = Order.antichainWidth P := rfl

/-- Every finite antichain `A : Finset P` has cardinality at most `posetWidth P`. -/
theorem card_le_posetWidth {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    A.card ≤ posetWidth P :=
  Order.card_le_antichainWidth hA

variable (P) in
/-- Every finite partial order admits an antichain achieving `posetWidth P`. -/
theorem exists_isAntichain_card_eq_posetWidth :
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = posetWidth P :=
  Order.exists_isAntichain_card_eq_antichainWidth P

variable (P) in
/-- Since every rank layer is an antichain, `ℓ(P) ≤ w(P)`. -/
theorem maxLayerSize_le_posetWidth : maxLayerSize P ≤ posetWidth P :=
  Finset.sup_le fun k _ ↦ card_le_posetWidth (isAntichain_rankLayer P k)

/-- An order isomorphism preserves `posetRank`. -/
theorem posetRank_orderIso (e : P ≃o Q) (x : P) : posetRank (e x) = posetRank x := by
  induction x using (Finite.to_wellFoundedLT (α := P)).induction with
  | ind x ih =>
    by_cases h : ∃ y : P, y < x
    · have hex : ∃ z : Q, z < e x := ⟨e h.choose, e.lt_iff_lt.mpr h.choose_spec⟩
      rw [posetRank_eq_sSup_add_one hex, posetRank_eq_sSup_add_one h]
      congr 1
      have hset : {n : ℕ | ∃ z : Q, z < e x ∧ posetRank z = n} =
          {n : ℕ | ∃ y : P, y < x ∧ posetRank y = n} := by
        ext n; constructor
        · rintro ⟨z, hz, rfl⟩
          have hyx : e.symm z < x := by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hz
          refine ⟨e.symm z, hyx, ?_⟩
          rw [← ih (e.symm z) hyx, e.apply_symm_apply]
        · rintro ⟨y, hy, rfl⟩; exact ⟨e y, e.lt_iff_lt.mpr hy, ih y hy⟩
      rw [hset]
    · have h' : ∀ z : Q, ¬ z < e x := fun z hz ↦
        h ⟨e.symm z, by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hz⟩
      push Not at h
      rw [posetRank_eq_zero_of_not_lt h', posetRank_eq_zero_of_not_lt h]

/-- Mapping a rank layer along an order isomorphism gives the corresponding rank layer. -/
theorem rankLayer_map_orderIso (e : P ≃o Q) (k : ℕ) :
    (rankLayer P k).map e.toEquiv.toEmbedding = rankLayer Q k := by
  ext q
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_rankLayer_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩; change posetRank (e p) = k; rw [posetRank_orderIso e p, hp]
  · intro hq; refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    rw [← posetRank_orderIso e (e.symm q), e.apply_symm_apply, hq]

/-- Order-isomorphic posets have equal layer sizes. -/
theorem layerSize_orderIso (e : P ≃o Q) (k : ℕ) : layerSize P k = layerSize Q k := by
  rw [layerSize_def, layerSize_def, ← rankLayer_map_orderIso e k, Finset.card_map]

/-- Order-isomorphic posets have equal rank height. -/
theorem rankHeight_orderIso (e : P ≃o Q) : rankHeight P = rankHeight Q := by
  refine le_antisymm (Finset.sup_le fun x _ ↦ ?_) (Finset.sup_le fun y _ ↦ ?_)
  · rw [← posetRank_orderIso e x]; exact posetRank_le_rankHeight (e x)
  · have h := posetRank_le_rankHeight (e.symm y)
    rw [← posetRank_orderIso e (e.symm y), e.apply_symm_apply] at h; exact h

/-- Order-isomorphic posets have equal maximum layer size. -/
theorem maxLayerSize_orderIso (e : P ≃o Q) : maxLayerSize P = maxLayerSize Q := by
  rw [maxLayerSize_def, maxLayerSize_def, Fintype.card_congr e.toEquiv]
  exact Finset.sup_congr rfl fun k _ ↦ layerSize_orderIso e k

/-- Order-isomorphic posets have equal width. -/
theorem posetWidth_orderIso (e : P ≃o Q) : posetWidth P = posetWidth Q :=
  _root_.OrderIso.antichainWidth_eq e

end RankAndLayers

/-! ### Unit flows, LYM posets, and Sperner posets -/

section UnitFlowAndLYM

variable {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]

omit [PartialOrder P] [Fintype P] in
/-- Number of chains in a multiset `𝒞` containing `x`. -/
noncomputable def chainHitCount (𝒞 : Multiset (Finset P)) (x : P) : ℕ :=
  (@Multiset.filter (Finset P) (fun C ↦ x ∈ C) (fun _ ↦ Classical.propDecidable _) 𝒞).card

omit [PartialOrder P] [Fintype P] in
/-- Definitional characterization of `chainHitCount`. -/
theorem chainHitCount_def (𝒞 : Multiset (Finset P)) (x : P) :
    chainHitCount 𝒞 x =
      (@Multiset.filter (Finset P) (fun C ↦ x ∈ C)
        (fun _ ↦ Classical.propDecidable _) 𝒞).card :=
  rfl

omit [PartialOrder P] [Fintype P] in
/-- When `[DecidableEq P]` is available, `chainHitCount 𝒞 x` equals `(𝒞.filter (x ∈ ·)).card`. -/
theorem chainHitCount_eq_card_filter [DecidableEq P] (𝒞 : Multiset (Finset P)) (x : P) :
    chainHitCount 𝒞 x = (𝒞.filter (x ∈ ·)).card := by
  rw [chainHitCount_def]
  induction 𝒞 using Multiset.induction_on with
  | empty => rfl
  | cons C 𝒞 ih =>
    by_cases hx : x ∈ C <;> simp [hx, ih]

variable (P) in
/-- A multiset `𝒞` of chains in `P` is a *unit flow* if `𝒞` is nonempty, every `C ∈ 𝒞` is a
chain in `P`, and for every `x : P`, the proportion of chains containing `x` is
`1 / layerSize P (posetRank x)`. -/
def IsUnitFlow (𝒞 : Multiset (Finset P)) : Prop :=
  𝒞 ≠ 0 ∧ (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) ∧
    ∀ x : P, (chainHitCount 𝒞 x : ℚ) / 𝒞.card = (1 : ℚ) / layerSize P (posetRank x)

variable (P) in
/-- Definitional characterization of `IsUnitFlow`. -/
theorem isUnitFlow_def (𝒞 : Multiset (Finset P)) :
    IsUnitFlow P 𝒞 ↔
      𝒞 ≠ 0 ∧ (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) ∧
        ∀ x : P, (chainHitCount 𝒞 x : ℚ) / 𝒞.card = (1 : ℚ) / layerSize P (posetRank x) :=
  Iff.rfl

variable (P) in
/-- Characterization of `IsUnitFlow` using an explicit `[DecidableEq P]` instance. -/
theorem isUnitFlow_iff_decidable [DecidableEq P] (𝒞 : Multiset (Finset P)) :
    IsUnitFlow P 𝒞 ↔
      𝒞 ≠ 0 ∧ (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) ∧
        ∀ x : P, ((𝒞.filter (x ∈ ·)).card : ℚ) / 𝒞.card =
          (1 : ℚ) / layerSize P (posetRank x) := by
  rw [isUnitFlow_def]
  simp only [chainHitCount_eq_card_filter]

/-- Cleared-denominator characterization of `IsUnitFlow` in `ℕ`. -/
theorem isUnitFlow_iff_mul_eq {𝒞 : Multiset (Finset P)} :
    IsUnitFlow P 𝒞 ↔
      𝒞 ≠ 0 ∧ (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) ∧
        ∀ x : P, chainHitCount 𝒞 x * layerSize P (posetRank x) = 𝒞.card := by
  rw [isUnitFlow_def]
  refine and_congr_right fun hne ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hC : (𝒞.card : ℚ) ≠ 0 := by exact_mod_cast (Multiset.card_pos.mpr hne).ne'
  have hL : (layerSize P (posetRank x) : ℚ) ≠ 0 := by exact_mod_cast (layerSize_pos x).ne'
  rw [div_eq_div_iff hC hL, one_mul]
  exact_mod_cast Iff.rfl

/-- Cleared-denominator characterization of `IsUnitFlow` with `[DecidableEq P]`. -/
theorem isUnitFlow_iff_mul_eq_decidable [DecidableEq P] {𝒞 : Multiset (Finset P)} :
    IsUnitFlow P 𝒞 ↔
      𝒞 ≠ 0 ∧ (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) ∧
        ∀ x : P, (𝒞.filter (x ∈ ·)).card * layerSize P (posetRank x) = 𝒞.card := by
  rw [isUnitFlow_iff_mul_eq]
  simp only [chainHitCount_eq_card_filter]

variable (P) in
/-- A finite partial order `P` is a *LYM poset* (strong Sperner poset) if every antichain
`A : Finset P` satisfies `∑ x ∈ A, 1 / layerSize P (posetRank x) ≤ 1`. -/
def IsLYMPoset : Prop :=
  ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) →
    ∑ x ∈ A, (1 : ℚ) / layerSize P (posetRank x) ≤ 1

variable (P) in
/-- Definitional characterization of `IsLYMPoset`. -/
theorem isLYMPoset_def :
    IsLYMPoset P ↔
      ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) →
        ∑ x ∈ A, (1 : ℚ) / layerSize P (posetRank x) ≤ 1 :=
  Iff.rfl

variable (P) in
/-- Characterization of `IsLYMPoset`. -/
@[simp, grind =] lemma isLYMPoset_iff :
    IsLYMPoset P ↔
      ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) →
        ∑ x ∈ A, (1 : ℚ) / layerSize P (posetRank x) ≤ 1 :=
  Iff.rfl

variable (P) in
/-- A finite partial order `P` is a *Sperner poset* if its width equals the size of its largest
rank layer (`posetWidth P = maxLayerSize P`). -/
def IsSpernerPoset : Prop := posetWidth P = maxLayerSize P

variable (P) in
/-- Definitional characterization of `IsSpernerPoset`. -/
theorem isSpernerPoset_def : IsSpernerPoset P ↔ posetWidth P = maxLayerSize P := Iff.rfl

variable (P) in
/-- Characterization of `IsSpernerPoset`. -/
@[simp, grind =] lemma isSpernerPoset_iff : IsSpernerPoset P ↔ posetWidth P = maxLayerSize P :=
  Iff.rfl

/-- `P` is Sperner if and only if `posetWidth P ≤ maxLayerSize P`. -/
theorem isSpernerPoset_iff_posetWidth_le :
    IsSpernerPoset P ↔ posetWidth P ≤ maxLayerSize P :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (maxLayerSize_le_posetWidth P)⟩

omit [Fintype P] in
private lemma card_inter_le_one_of_isAntichain_of_isChain [DecidableEq P] {A C : Finset P}
    (hA : IsAntichain (· ≤ ·) (A : Set P)) (hC : IsChain (· ≤ ·) (C : Set P)) :
    (A ∩ C).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  rw [Finset.mem_inter] at hx hy
  by_contra hne
  exact (hC hx.2 hy.2 hne).elim (hA hx.1 hy.1 hne) (hA hy.1 hx.1 (Ne.symm hne))

omit [Fintype P] in
private lemma sum_card_filter_mem_le_card [DecidableEq P] (A : Finset P)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) (𝒞 : Multiset (Finset P))
    (h𝒞 : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) :
    ∑ x ∈ A, (𝒞.filter (x ∈ ·)).card ≤ 𝒞.card := by
  induction 𝒞 using Multiset.induction_on with
  | empty => simp
  | cons C 𝒞 ih =>
    have hC : IsChain (· ≤ ·) (C : Set P) := h𝒞 C (Multiset.mem_cons_self C 𝒞)
    have h𝒞' : ∀ D ∈ 𝒞, IsChain (· ≤ ·) (D : Set P) :=
      fun D hD ↦ h𝒞 D (Multiset.mem_cons_of_mem hD)
    have hstep : ∀ x ∈ A, ((C ::ₘ 𝒞).filter (x ∈ ·)).card =
        (if x ∈ C then 1 else 0) + (𝒞.filter (x ∈ ·)).card := fun x _ ↦ by
      rw [Multiset.filter_cons]; split_ifs <;> simp [add_comm]
    have hinter : ∑ x ∈ A, (if x ∈ C then 1 else 0) = (A ∩ C).card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones]
    have hle1 : (A ∩ C).card ≤ 1 := card_inter_le_one_of_isAntichain_of_isChain hA hC
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hinter, Multiset.card_cons]
    have ih' := ih h𝒞'
    omega

/-- Any finite poset admitting a unit flow is a LYM poset. -/
theorem IsUnitFlow.isLYMPoset {𝒞 : Multiset (Finset P)} (h𝒞 : IsUnitFlow P 𝒞) :
    IsLYMPoset P := by
  classical
  rw [isUnitFlow_iff_decidable] at h𝒞
  intro A hA
  have hCpos : (0 : ℚ) < 𝒞.card := by exact_mod_cast Multiset.card_pos.mpr h𝒞.1
  have hsum_le : ∑ x ∈ A, (𝒞.filter (x ∈ ·)).card ≤ 𝒞.card :=
    sum_card_filter_mem_le_card A hA 𝒞 h𝒞.2.1
  calc ∑ x ∈ A, (1 : ℚ) / layerSize P (posetRank x)
    _ = ∑ x ∈ A, ((𝒞.filter (x ∈ ·)).card : ℚ) / 𝒞.card :=
      Finset.sum_congr rfl fun x _ ↦ (h𝒞.2.2 x).symm
    _ = (∑ x ∈ A, ((𝒞.filter (x ∈ ·)).card : ℚ)) / 𝒞.card := by rw [Finset.sum_div]
    _ ≤ (𝒞.card : ℚ) / 𝒞.card := by gcongr; exact_mod_cast hsum_le
    _ = 1 := div_self hCpos.ne'

/-- Every LYM poset is a Sperner poset. -/
theorem IsLYMPoset.isSpernerPoset (hP : IsLYMPoset P) : IsSpernerPoset P := by
  rw [isSpernerPoset_iff_posetWidth_le]
  obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_posetWidth P
  rw [← hcard]
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  have hMpos : (0 : ℚ) < maxLayerSize P := by
    exact_mod_cast Nat.lt_of_lt_of_le (layerSize_pos x₀)
      (layerSize_le_maxLayerSize (posetRank x₀))
  have hle_rat : (A.card : ℚ) / maxLayerSize P ≤ 1 := by
    calc (A.card : ℚ) / maxLayerSize P
      _ = ∑ _x ∈ A, (1 : ℚ) / maxLayerSize P := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ x ∈ A, (1 : ℚ) / layerSize P (posetRank x) := Finset.sum_le_sum fun x _ ↦ by
        have hpos : (0 : ℚ) < layerSize P (posetRank x) := by exact_mod_cast layerSize_pos x
        have hle : (layerSize P (posetRank x) : ℚ) ≤ maxLayerSize P := by
          exact_mod_cast layerSize_le_maxLayerSize (posetRank x)
        exact div_le_div_of_nonneg_left zero_le_one hpos hle
      _ ≤ 1 := hP A hA
  exact_mod_cast (div_le_one₀ hMpos).mp hle_rat

/-- Mapping a unit flow along an order isomorphism yields a unit flow on the target poset. -/
theorem OrderIso.isUnitFlow_map (e : P ≃o Q) {𝒞 : Multiset (Finset P)} (h𝒞 : IsUnitFlow P 𝒞) :
    IsUnitFlow Q (𝒞.map (Finset.map e.toEquiv.toEmbedding)) := by
  classical
  rw [isUnitFlow_iff_mul_eq_decidable] at h𝒞 ⊢
  refine ⟨by simpa using h𝒞.1, fun D hD ↦ ?_, fun q ↦ ?_⟩
  · rw [Multiset.mem_map] at hD; obtain ⟨C, hC, rfl⟩ := hD
    intro a ha b hb hab
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
    exact (h𝒞.2.1 C hC ha' hb' (fun h ↦ hab (congrArg e h))).imp
      (fun h ↦ e.monotone h) (fun h ↦ e.monotone h)
  · have hfilt : ((𝒞.map (Finset.map e.toEquiv.toEmbedding)).filter (q ∈ ·)).card =
        (𝒞.filter (e.symm q ∈ ·)).card := by
      rw [Multiset.filter_map, Multiset.card_map]
      congr 1; refine Multiset.filter_congr fun C _ ↦ ?_
      simp only [Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨p, hp, hpe⟩ ↦ by
        have hp' : e p = q := hpe
        rw [← hp', e.symm_apply_apply]; exact hp,
        fun h ↦ ⟨e.symm q, h, e.apply_symm_apply q⟩⟩
    rw [hfilt, Multiset.card_map, ← layerSize_orderIso e]
    have hrank : posetRank (e.symm q) = posetRank q := by
      rw [← posetRank_orderIso e (e.symm q), e.apply_symm_apply]
    rw [← hrank]; exact h𝒞.2.2 (e.symm q)

private lemma orderIso_isLYMPoset_mp {R S : Type*} [PartialOrder R] [Fintype R]
    [PartialOrder S] [Fintype S] (f : R ≃o S) (hR : IsLYMPoset R) : IsLYMPoset S := by
  intro B hB
  let A : Finset R := B.map f.symm.toEquiv.toEmbedding
  have hA : IsAntichain (· ≤ ·) (A : Set R) := by
    intro x hx y hy hne hxy
    simp only [A, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
    exact hB hx' hy' (fun h ↦ hne (congrArg f.symm h)) (f.symm.le_iff_le.mp hxy)
  have hsum : ∑ y ∈ B, (1 : ℚ) / layerSize S (posetRank y) =
      ∑ x ∈ A, (1 : ℚ) / layerSize R (posetRank x) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hrank : posetRank (f.symm y) = posetRank y := by
      rw [← posetRank_orderIso f (f.symm y), f.apply_symm_apply]
    rw [← layerSize_orderIso f, ← hrank]; rfl
  rw [hsum]; exact hR A hA

/-- Being a LYM poset is invariant under order isomorphism. -/
theorem OrderIso.isLYMPoset_iff (e : P ≃o Q) : IsLYMPoset P ↔ IsLYMPoset Q :=
  ⟨orderIso_isLYMPoset_mp e, orderIso_isLYMPoset_mp e.symm⟩

/-- Being a Sperner poset is invariant under order isomorphism. -/
theorem OrderIso.isSpernerPoset_iff (e : P ≃o Q) : IsSpernerPoset P ↔ IsSpernerPoset Q := by
  rw [isSpernerPoset_def, isSpernerPoset_def, posetWidth_orderIso e, maxLayerSize_orderIso e]

end UnitFlowAndLYM

/-! ### Boolean lattice, YMBL inequality, and Sperner's theorem -/

section BooleanLattice

variable {α : Type*} [Fintype α]

/-- In `Finset α`, the rank of a finite set `s` equals its cardinality `s.card`. -/
theorem posetRank_finset (s : Finset α) : posetRank s = s.card := by
  classical
  refine posetRank_eq_of_graded Finset.card (fun t ht ↦ by simp [isMin_iff_eq_bot.mp ht])
    (fun t u htu ↦ ?_) s
  obtain ⟨a, ha, rfl⟩ := htu.exists_finset_insert
  exact Finset.card_insert_of_notMem ha

/-- The `k`-th rank layer of `Finset α` is `(Finset.univ : Finset α).powersetCard k`. -/
theorem rankLayer_finset (k : ℕ) :
    rankLayer (Finset α) k = (Finset.univ : Finset α).powersetCard k := by
  ext s; simp [mem_rankLayer_iff, posetRank_finset, Finset.mem_powersetCard]

/-- The `k`-th layer size of `Finset α` is `(Fintype.card α).choose k`. -/
theorem layerSize_finset (k : ℕ) :
    layerSize (Finset α) k = (Fintype.card α).choose k := by
  rw [layerSize_def, rankLayer_finset, Finset.card_powersetCard, Finset.card_univ]

/-- The largest layer size of `Finset α` is `(Fintype.card α).choose (Fintype.card α / 2)`. -/
theorem maxLayerSize_finset :
    maxLayerSize (Finset α) = (Fintype.card α).choose (Fintype.card α / 2) := by
  apply le_antisymm
  · rw [maxLayerSize_def]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [layerSize_finset (α := α)]
    exact Nat.choose_le_middle k (Fintype.card α)
  · rw [← layerSize_finset (α := α) (Fintype.card α / 2)]
    exact layerSize_le_maxLayerSize (Fintype.card α / 2)

private noncomputable def stdInitialSet (e : Fin (Fintype.card α) ≃ α)
    (k : Fin (Fintype.card α + 1)) : Finset α :=
  (Finset.univ : Finset (Fin k.1)).map
    ⟨fun i ↦ e (Fin.castLE (Nat.lt_succ_iff.mp k.2) i),
      fun _ _ hij ↦ Fin.castLE_injective _ (e.injective hij)⟩

private lemma card_stdInitialSet (e : Fin (Fintype.card α) ≃ α)
    (k : Fin (Fintype.card α + 1)) : (stdInitialSet e k).card = k.1 := by
  simp [stdInitialSet]

private lemma stdInitialSet_mono (e : Fin (Fintype.card α) ≃ α)
    {k₁ k₂ : Fin (Fintype.card α + 1)} (hk : k₁ ≤ k₂) :
    stdInitialSet e k₁ ⊆ stdInitialSet e k₂ := by
  intro a ha
  simp only [stdInitialSet, Finset.mem_map, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨i, rfl⟩ := ha
  exact ⟨Fin.castLE hk i, rfl⟩

private noncomputable def permChain [DecidableEq α] (e : Fin (Fintype.card α) ≃ α)
    (σ : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image fun k : Fin (Fintype.card α + 1) ↦ (stdInitialSet e k).map σ.toEmbedding

private lemma isChain_permChain [DecidableEq α] (e : Fin (Fintype.card α) ≃ α)
    (σ : Equiv.Perm α) : IsChain (· ≤ ·) (permChain e σ : Set (Finset α)) := by
  intro s hs t ht _
  simp only [permChain, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range] at hs ht
  obtain ⟨k₁, rfl⟩ := hs; obtain ⟨k₂, rfl⟩ := ht
  rcases le_total k₁ k₂ with h | h
  · exact Or.inl (Finset.map_subset_map.mpr (stdInitialSet_mono e h))
  · exact Or.inr (Finset.map_subset_map.mpr (stdInitialSet_mono e h))

private lemma mem_permChain_iff_eq [DecidableEq α] (e : Fin (Fintype.card α) ≃ α)
    (σ : Equiv.Perm α) {s : Finset α} :
    s ∈ permChain e σ ↔
      (stdInitialSet e ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s)⟩).map
        σ.toEmbedding = s := by
  simp only [permChain, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    have hcard : k.1 = s.card := by
      have hc := congrArg Finset.card hk; rw [Finset.card_map, card_stdInitialSet] at hc; exact hc
    rwa [← (Fin.ext hcard : k = ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s)⟩)]
  · intro h; exact ⟨⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s)⟩, h⟩

private lemma exists_perm_map_eq_of_card_eq {β : Type*} [Finite β] {s₁ s₂ : Finset β}
    (hcard : s₁.card = s₂.card) : ∃ τ : Equiv.Perm β, s₁.map τ.toEmbedding = s₂ := by
  have hfin : Fintype β := Fintype.ofFinite β
  classical
  have h1 : Fintype.card s₁ = Fintype.card s₂ := by simpa using hcard
  have h2 : Fintype.card {a : β // a ∉ s₁} = Fintype.card {a : β // a ∉ s₂} := by
    have hs1 : Fintype.card s₁ + Fintype.card {a : β // a ∉ s₁} = Fintype.card β := by
      simpa [Finset.card_compl] using Finset.card_add_card_compl s₁
    have hs2 : Fintype.card s₂ + Fintype.card {a : β // a ∉ s₂} = Fintype.card β := by
      simpa [Finset.card_compl] using Finset.card_add_card_compl s₂
    omega
  let e₁ : {a : β // a ∈ s₁} ≃ {a : β // a ∈ s₂} := Fintype.equivOfCardEq h1
  let e₂ : {a : β // a ∉ s₁} ≃ {a : β // a ∉ s₂} := Fintype.equivOfCardEq h2
  let τ : Equiv.Perm β :=
    (Equiv.sumCompl (· ∈ s₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s₂)))
  refine ⟨τ, Finset.ext fun a ↦ ?_⟩
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e₁ ⟨x, hx⟩).2
  · intro ha
    refine ⟨(e₁.symm ⟨a, ha⟩).1, (e₁.symm ⟨a, ha⟩).2, ?_⟩
    simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨a, ha⟩).2,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, e₁.apply_symm_apply]

/-- **Yamamoto-Meshalkin-Bollobás-Lubell unit flow**: letting `Equiv.Perm α` act on a standard
maximal chain in `Finset α` produces a unit flow on `Finset α`. -/
theorem ymbl_finset_unitFlow : ∃ 𝒞 : Multiset (Finset (Finset α)), IsUnitFlow (Finset α) 𝒞 := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let 𝒞 : Multiset (Finset (Finset α)) :=
    (Finset.univ : Finset (Equiv.Perm α)).val.map (permChain e)
  refine ⟨𝒞, ?_⟩
  rw [isUnitFlow_iff_mul_eq_decidable]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hmem : permChain e (1 : Equiv.Perm α) ∈ 𝒞 :=
      Multiset.mem_map.mpr ⟨1, Finset.mem_univ 1, rfl⟩
    rw [h0] at hmem; exact Multiset.notMem_zero _ hmem
  · intro C hC; rw [Multiset.mem_map] at hC; obtain ⟨σ, _, rfl⟩ := hC
    exact isChain_permChain e σ
  · intro s
    let k : ℕ := s.card
    have hconst : ∀ s₁ s₂ : Finset α, s₁.card = k → s₂.card = k →
        (𝒞.filter (s₁ ∈ ·)).card = (𝒞.filter (s₂ ∈ ·)).card := by
      intro s₁ s₂ hs₁ hs₂
      obtain ⟨τ, hτ⟩ := exists_perm_map_eq_of_card_eq (hs₁.trans hs₂.symm)
      have hcard_eq : ∀ u : Finset α, u.card = k →
          (𝒞.filter (u ∈ ·)).card =
            (Finset.univ.filter fun σ : Equiv.Perm α ↦
              (stdInitialSet e ⟨k, Nat.lt_succ_of_le (hs₁ ▸ Finset.card_le_univ s₁)⟩).map
                σ.toEmbedding = u).card := by
        intro u hu
        have hkeq : (⟨u.card, Nat.lt_succ_of_le (Finset.card_le_univ u)⟩ :
            Fin (Fintype.card α + 1)) =
            ⟨k, Nat.lt_succ_of_le (hs₁ ▸ Finset.card_le_univ s₁)⟩ := Fin.ext hu
        rw [Multiset.filter_map, Multiset.card_map]
        change (Finset.univ.filter fun σ : Equiv.Perm α ↦ u ∈ permChain e σ).card = _
        congr 1; ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_permChain_iff_eq, hkeq]
      rw [hcard_eq s₁ hs₁, hcard_eq s₂ hs₂]
      refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        have hcomp : σ.toEmbedding.trans τ.toEmbedding = (τ * σ).toEmbedding := rfl
        rw [← hcomp, ← Finset.map_map, hσ, hτ]
      · intro σ₂ hσ₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₂ ⊢
        refine ⟨τ⁻¹ * σ₂, ?_, by simp⟩
        have hcomp : σ₂.toEmbedding.trans τ⁻¹.toEmbedding = (τ⁻¹ * σ₂).toEmbedding := rfl
        have hinv : τ.toEmbedding.trans τ⁻¹.toEmbedding = Function.Embedding.refl α := by
          ext x; simp
        rw [← hcomp, ← Finset.map_map, hσ₂, ← hτ, Finset.map_map, hinv, Finset.map_refl]
    have hsum : ∑ t ∈ rankLayer (Finset α) k, (𝒞.filter (t ∈ ·)).card = 𝒞.card := by
      have hdisj : ∀ C ∈ 𝒞, (rankLayer (Finset α) k ∩ C).card = 1 := by
        intro C hC; rw [Multiset.mem_map] at hC; obtain ⟨σ, _, rfl⟩ := hC
        let kFin : Fin (Fintype.card α + 1) := ⟨k, Nat.lt_succ_of_le (Finset.card_le_univ s)⟩
        let s₀ : Finset α := (stdInitialSet e kFin).map σ.toEmbedding
        have hs₀_mem : s₀ ∈ rankLayer (Finset α) k ∩ permChain e σ :=
          Finset.mem_inter.mpr ⟨by rw [mem_rankLayer_iff, posetRank_finset]; simp [s₀,
            card_stdInitialSet, kFin], by
              simp only [permChain, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨kFin, rfl⟩⟩
        have hle := card_inter_le_one_of_isAntichain_of_isChain
          (isAntichain_rankLayer (Finset α) k) (isChain_permChain e σ)
        have hpos := Finset.card_pos.mpr ⟨s₀, hs₀_mem⟩
        omega
      clear hconst
      revert hdisj
      induction 𝒞 using Multiset.induction_on with
      | empty => intro _; simp
      | cons C 𝒞' ih =>
        intro hdisj
        have hstep : ∀ t ∈ rankLayer (Finset α) k, ((C ::ₘ 𝒞').filter (t ∈ ·)).card =
            (if t ∈ C then 1 else 0) + (𝒞'.filter (t ∈ ·)).card := fun t _ ↦ by
          rw [Multiset.filter_cons]; split_ifs <;> simp [add_comm]
        have hinter : ∑ t ∈ rankLayer (Finset α) k, (if t ∈ C then 1 else 0) =
            (rankLayer (Finset α) k ∩ C).card := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hinter,
          hdisj C (Multiset.mem_cons_self C 𝒞'),
          ih (fun D hD ↦ hdisj D (Multiset.mem_cons_of_mem hD)), Multiset.card_cons, add_comm]
    have hsum_const : ∑ t ∈ rankLayer (Finset α) k, (𝒞.filter (t ∈ ·)).card =
        layerSize (Finset α) k * (𝒞.filter (s ∈ ·)).card := by
      calc ∑ t ∈ rankLayer (Finset α) k, (𝒞.filter (t ∈ ·)).card
        _ = ∑ _t ∈ rankLayer (Finset α) k, (𝒞.filter (s ∈ ·)).card :=
          Finset.sum_congr rfl fun t ht ↦
            hconst t s (by rw [mem_rankLayer_iff, posetRank_finset] at ht; exact ht) rfl
        _ = layerSize (Finset α) k * (𝒞.filter (s ∈ ·)).card := by
          rw [Finset.sum_const, smul_eq_mul, layerSize_def]
    rw [posetRank_finset s]
    change (𝒞.filter (s ∈ ·)).card * layerSize (Finset α) k = 𝒞.card
    rw [mul_comm, ← hsum_const, hsum]

/-- **Yamamoto-Meshalkin-Bollobás-Lubell theorem**: `Finset α` is a LYM poset. -/
theorem ymbl_finset_isLYMPoset : IsLYMPoset (Finset α) :=
  let ⟨_, h𝒞⟩ := ymbl_finset_unitFlow (α := α)
  h𝒞.isLYMPoset

/-- **Sperner's theorem**: `Finset α` is a Sperner poset (`posetWidth = maxLayerSize`). -/
theorem sperner_finset : IsSpernerPoset (Finset α) :=
  (ymbl_finset_isLYMPoset (α := α)).isSpernerPoset

/-- **Sperner's theorem (explicit formula)**: the width of `Finset α` equals the middle binomial
coefficient `(Fintype.card α).choose (Fintype.card α / 2)`. -/
theorem posetWidth_finset :
    posetWidth (Finset α) = (Fintype.card α).choose (Fintype.card α / 2) := by
  rw [(isSpernerPoset_def (Finset α)).mp (sperner_finset (α := α)), maxLayerSize_finset]

end BooleanLattice

/-! ### Kleitman's theorem and bipartite couplings -/

section KleitmanUnitFlow

variable {P : Type*} [PartialOrder P] [Fintype P]

variable (P) in
/-- A finite partial order `P` satisfies the *two-layer LYM property* if the LYM inequality holds
for every antichain contained in two consecutive rank layers `P_k ∪ P_{k+1}`. -/
def HasTwoLayerLYM : Prop :=
  ∀ k : ℕ, ∀ A : Finset P,
    (A : Set P) ⊆ (rankLayer P k : Set P) ∪ (rankLayer P (k + 1) : Set P) →
    IsAntichain (· ≤ ·) (A : Set P) →
    ∑ x ∈ A, (1 : ℚ) / layerSize P (posetRank x) ≤ 1

variable (P) in
/-- Definitional characterization of `HasTwoLayerLYM`. -/
theorem hasTwoLayerLYM_def :
    HasTwoLayerLYM P ↔
      ∀ k : ℕ, ∀ A : Finset P,
        (A : Set P) ⊆ (rankLayer P k : Set P) ∪ (rankLayer P (k + 1) : Set P) →
        IsAntichain (· ≤ ·) (A : Set P) →
        ∑ x ∈ A, (1 : ℚ) / layerSize P (posetRank x) ≤ 1 :=
  Iff.rfl

variable (P) in
/-- Characterization of `HasTwoLayerLYM`. -/
@[simp, grind =] lemma hasTwoLayerLYM_iff :
    HasTwoLayerLYM P ↔
      ∀ k : ℕ, ∀ A : Finset P,
        (A : Set P) ⊆ (rankLayer P k : Set P) ∪ (rankLayer P (k + 1) : Set P) →
        IsAntichain (· ≤ ·) (A : Set P) →
        ∑ x ∈ A, (1 : ℚ) / layerSize P (posetRank x) ≤ 1 :=
  Iff.rfl

/-- Every LYM poset satisfies the two-layer LYM property. -/
theorem IsLYMPoset.hasTwoLayerLYM (hP : IsLYMPoset P) : HasTwoLayerLYM P :=
  fun _ A _ hA ↦ hP A hA

private lemma card_filter_mem_subtype_eq [DecidableEq P] {k : ℕ} (A : Finset P) :
    (Finset.univ.filter fun x : {x : P // posetRank x = k} ↦ x.1 ∈ A).card =
      (A ∩ rankLayer P k).card := by
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, mem_rankLayer_iff.mpr x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
  rw [Finset.mem_inter, mem_rankLayer_iff] at hx
  exact ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩

private lemma sum_inv_layerSize_eq {k : ℕ} (S : Finset P) (hS : ∀ x ∈ S, posetRank x = k) :
    ∑ x ∈ S, (1 : ℚ) / layerSize P (posetRank x) = (S.card : ℚ) / layerSize P k := by
  have hcon : ∑ x ∈ S, (1 : ℚ) / layerSize P (posetRank x) =
      ∑ _x ∈ S, (1 : ℚ) / layerSize P k :=
    Finset.sum_congr rfl fun x hx ↦ by rw [hS x hx]
  rw [hcon, Finset.sum_const, nsmul_eq_mul, mul_one_div]

private lemma hasTwoLayerLYM_of_normalizedMatching
    (hmatch : ∀ k : ℕ, ∀ (A : Finset {x : P // posetRank x = k})
      (B : Finset {y : P // posetRank y = k + 1}),
      (∀ x ∈ A, ∀ y, x.1 < y.1 → y ∈ B) →
      A.card * layerSize P (k + 1) ≤ B.card * layerSize P k) :
    HasTwoLayerLYM P := by
  classical
  intro k A hAsub hA
  let A₀ : Finset {x : P // posetRank x = k} := Finset.univ.filter fun x ↦ x.1 ∈ A
  let A₁ : Finset {y : P // posetRank y = k + 1} := Finset.univ.filter fun y ↦ y.1 ∈ A
  have hA_disj : Disjoint (A ∩ rankLayer P k) (A ∩ rankLayer P (k + 1)) :=
    Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
      rw [Finset.mem_inter, mem_rankLayer_iff] at hx₀ hx₁; omega
  have hA_eq : A = (A ∩ rankLayer P k) ∪ (A ∩ rankLayer P (k + 1)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx ↦ (hAsub (Finset.mem_coe.mpr hx)).imp (fun h ↦ ⟨hx, Finset.mem_coe.mp h⟩)
      (fun h ↦ ⟨hx, Finset.mem_coe.mp h⟩), fun h ↦ h.elim (·.1) (·.1)⟩
  have hs₀ : ∑ x ∈ A ∩ rankLayer P k, (1 : ℚ) / layerSize P (posetRank x) =
      (A₀.card : ℚ) / layerSize P k := by
    rw [sum_inv_layerSize_eq _ fun x hx ↦ mem_rankLayer_iff.mp (Finset.mem_inter.mp hx).2,
      card_filter_mem_subtype_eq]
  have hs₁ : ∑ y ∈ A ∩ rankLayer P (k + 1), (1 : ℚ) / layerSize P (posetRank y) =
      (A₁.card : ℚ) / layerSize P (k + 1) := by
    rw [sum_inv_layerSize_eq _ fun y hy ↦ mem_rankLayer_iff.mp (Finset.mem_inter.mp hy).2,
      card_filter_mem_subtype_eq]
  conv_lhs => rw [hA_eq, Finset.sum_union hA_disj, hs₀, hs₁]
  by_cases hne₀ : (rankLayer P k).Nonempty
  · by_cases hne₁ : (rankLayer P (k + 1)).Nonempty
    · let B : Finset {y : P // posetRank y = k + 1} := A₁ᶜ
      have hclosed : ∀ x ∈ A₀, ∀ y : {y : P // posetRank y = k + 1}, x.1 < y.1 → y ∈ B := by
        intro x hx y hxy; rw [Finset.mem_filter] at hx; simp only [B, Finset.mem_compl]
        intro hyA
        exact hA (Finset.mem_coe.mpr hx.2) (Finset.mem_coe.mpr (Finset.mem_filter.mp hyA).2)
          hxy.ne hxy.le
      have hmul_nat := hmatch k A₀ B hclosed
      have hB_card : B.card + A₁.card = layerSize P (k + 1) := by
        rw [← fintype_card_subtype_posetRank_eq (P := P) (k + 1)]
        exact Finset.card_compl_add_card A₁
      have hmul_nat' : A₀.card * layerSize P (k + 1) + layerSize P k * A₁.card ≤
          layerSize P k * layerSize P (k + 1) := by
        calc A₀.card * layerSize P (k + 1) + layerSize P k * A₁.card
          _ ≤ B.card * layerSize P k + layerSize P k * A₁.card := by gcongr
          _ = layerSize P k * (B.card + A₁.card) := by ring
          _ = layerSize P k * layerSize P (k + 1) := by rw [hB_card]
      have hL₀Q : (0 : ℚ) < layerSize P k := by
        exact_mod_cast layerSize_pos_iff_nonempty.mpr hne₀
      have hL₁Q : (0 : ℚ) < layerSize P (k + 1) := by
        exact_mod_cast layerSize_pos_iff_nonempty.mpr hne₁
      rw [div_add_div _ _ hL₀Q.ne' hL₁Q.ne', div_le_one₀ (mul_pos hL₀Q hL₁Q)]
      exact_mod_cast hmul_nat'
    · have hA₁_empty : A₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun y _ ↦ hne₁ ⟨y.1, mem_rankLayer_iff.mpr y.2⟩
      have hL₀Q : (0 : ℚ) < layerSize P k := by
        exact_mod_cast layerSize_pos_iff_nonempty.mpr hne₀
      have hA₀_le : A₀.card ≤ layerSize P k :=
        (fintype_card_subtype_posetRank_eq (P := P) k) ▸ A₀.card_le_univ
      rw [hA₁_empty]; simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero]
      exact (div_le_one₀ hL₀Q).mpr (by exact_mod_cast hA₀_le)
  · have hA₀_empty : A₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun x _ ↦ hne₀ ⟨x.1, mem_rankLayer_iff.mpr x.2⟩
    rw [hA₀_empty]; simp only [Finset.card_empty, Nat.cast_zero, zero_div, zero_add]
    by_cases hne₁ : (rankLayer P (k + 1)).Nonempty
    · have hL₁Q : (0 : ℚ) < layerSize P (k + 1) := by
        exact_mod_cast layerSize_pos_iff_nonempty.mpr hne₁
      have hA₁_le : A₁.card ≤ layerSize P (k + 1) :=
        (fintype_card_subtype_posetRank_eq (P := P) (k + 1)) ▸ A₁.card_le_univ
      exact (div_le_one₀ hL₁Q).mpr (by exact_mod_cast hA₁_le)
    · have hA₁_empty : A₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun y _ ↦ hne₁ ⟨y.1, mem_rankLayer_iff.mpr y.2⟩
      rw [hA₁_empty]; norm_num

/-- If every pair of nonempty consecutive rank layers admits a `K`-valued edge-supported coupling
along `(· < ·)` with uniform layer-inverse marginals, then `P` satisfies `HasTwoLayerLYM P`. -/
theorem hasTwoLayerLYM_of_couplings_over (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    (hcoupl : ∀ k : ℕ, (rankLayer P k).Nonempty → (rankLayer P (k + 1)).Nonempty →
      ∃ f : {x : P // posetRank x = k} → {y : P // posetRank y = k + 1} → K,
        TauCeti.IsEdgeSupportedCoupling (fun x y ↦ x.1 < y.1)
          (fun _ ↦ (1 : K) / layerSize P k)
          (fun _ ↦ (1 : K) / layerSize P (k + 1)) f) :
    HasTwoLayerLYM P := by
  classical
  refine hasTwoLayerLYM_of_normalizedMatching fun k A B hAB ↦ ?_
  by_cases hne₀ : (rankLayer P k).Nonempty
  · by_cases hne₁ : (rankLayer P (k + 1)).Nonempty
    · obtain ⟨f, hf⟩ := hcoupl k hne₀ hne₁
      have hhall := hf.sum_le_of_closed hAB
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hhall
      have hL₀K : (0 : K) < layerSize P k := by
        exact_mod_cast layerSize_pos_iff_nonempty.mpr hne₀
      have hL₁K : (0 : K) < layerSize P (k + 1) := by
        exact_mod_cast layerSize_pos_iff_nonempty.mpr hne₁
      rw [div_le_div_iff₀ hL₀K hL₁K] at hhall; exact_mod_cast hhall
    · have h0 : layerSize P (k + 1) = 0 := by
        rw [layerSize_def, Finset.card_eq_zero]
        exact Finset.not_nonempty_iff_eq_empty.mp hne₁
      rw [h0, mul_zero]; exact Nat.zero_le _
  · have hA_empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun x _ ↦ hne₀ ⟨x.1, mem_rankLayer_iff.mpr x.2⟩
    rw [hA_empty, Finset.card_empty, zero_mul]; exact Nat.zero_le _

/-- Rational coupling specialization of `hasTwoLayerLYM_of_couplings_over`: if every pair of
nonempty consecutive rank layers admits a `ℚ`-valued `TauCeti.IsEdgeSupportedCoupling` along
`(· < ·)` with marginals `1 / layerSize P k` and `1 / layerSize P (k + 1)`, then
`HasTwoLayerLYM P` holds. -/
theorem hasTwoLayerLYM_of_couplings
    (hcoupl : ∀ k : ℕ, (rankLayer P k).Nonempty → (rankLayer P (k + 1)).Nonempty →
      ∃ f : {x : P // posetRank x = k} → {y : P // posetRank y = k + 1} → ℚ,
        TauCeti.IsEdgeSupportedCoupling (fun x y ↦ x.1 < y.1)
          (fun _ ↦ (1 : ℚ) / layerSize P k)
          (fun _ ↦ (1 : ℚ) / layerSize P (k + 1)) f) :
    HasTwoLayerLYM P :=
  hasTwoLayerLYM_of_couplings_over ℚ hcoupl

/-- Normalized matching characterization of `HasTwoLayerLYM`: for every `k : ℕ`, every subset `A`
of layer `k` and neighborhood-closed `B` in layer `k + 1` satisfy
`A.card * layerSize P (k + 1) ≤ B.card * layerSize P k`. -/
theorem hasTwoLayerLYM_iff_forall_normalizedMatching :
    HasTwoLayerLYM P ↔
      ∀ k : ℕ, ∀ (A : Finset {x : P // posetRank x = k})
        (B : Finset {y : P // posetRank y = k + 1}),
        (∀ x ∈ A, ∀ y, x.1 < y.1 → y ∈ B) →
        A.card * layerSize P (k + 1) ≤ B.card * layerSize P k := by
  classical
  refine ⟨fun hLYM k A B hAB ↦ ?_, hasTwoLayerLYM_of_normalizedMatching⟩
  by_cases hne₀ : (rankLayer P k).Nonempty
  · by_cases hne₁ : (rankLayer P (k + 1)).Nonempty
    · let A' : Finset P := A.map ⟨Subtype.val, Subtype.val_injective⟩
      let B' : Finset P := B.map ⟨Subtype.val, Subtype.val_injective⟩
      let C : Finset P := rankLayer P (k + 1) \ B'
      have hA_rank : ∀ u ∈ A', posetRank u = k := fun u hu ↦ by
        rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩; exact a.2
      have hC_rank : ∀ u ∈ C, posetRank u = k + 1 := fun u hu ↦
        mem_rankLayer_iff.mp (Finset.mem_sdiff.mp hu).1
      have hS_sub : ((A' ∪ C : Finset P) : Set P) ⊆
          (rankLayer P k : Set P) ∪ (rankLayer P (k + 1) : Set P) := fun x hx ↦
        (Finset.mem_union.mp (Finset.mem_coe.mp hx)).imp
          (fun hxA ↦ Finset.mem_coe.mpr (mem_rankLayer_iff.mpr (hA_rank x hxA)))
          (fun hxC ↦ Finset.mem_coe.mpr (Finset.mem_sdiff.mp hxC).1)
      have hS_anti : IsAntichain (· ≤ ·) ((A' ∪ C : Finset P) : Set P) := by
        intro x hx y hy hne hxy
        rw [Finset.mem_coe, Finset.mem_union] at hx hy
        rcases hx with hxA | hxC <;> rcases hy with hyA | hyC
        · have := hA_rank x hxA; have := hA_rank y hyA
          have := posetRank_strictMono (lt_of_le_of_ne hxy hne); omega
        · have h2 := hC_rank y hyC
          rcases Finset.mem_map.mp hxA with ⟨a, haA, rfl⟩
          exact (Finset.mem_sdiff.mp hyC).2
            (Finset.mem_map.mpr ⟨⟨y, h2⟩, hAB a haA ⟨y, h2⟩ (lt_of_le_of_ne hxy hne), rfl⟩)
        · have := hC_rank x hxC; have := hA_rank y hyA
          have := posetRank_strictMono (lt_of_le_of_ne hxy hne); omega
        · have := hC_rank x hxC; have := hC_rank y hyC
          have := posetRank_strictMono (lt_of_le_of_ne hxy hne); omega
      have hdisj : Disjoint A' C := Finset.disjoint_left.mpr fun x hxA hxC ↦ by
        have := hA_rank x hxA; have := hC_rank x hxC; omega
      have hB'_sub : B' ⊆ rankLayer P (k + 1) := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩; exact mem_rankLayer_iff.mpr b.2
      have hBC_card : B.card + C.card = layerSize P (k + 1) := by
        have hB'_card : B'.card = B.card := Finset.card_map _
        have hsdiff := Finset.card_sdiff_add_card_eq_card hB'_sub
        change C.card + B'.card = layerSize P (k + 1) at hsdiff; omega
      have hLYM_S := hLYM k (A' ∪ C) hS_sub hS_anti
      rw [Finset.sum_union hdisj, sum_inv_layerSize_eq _ hA_rank,
        sum_inv_layerSize_eq _ hC_rank, Finset.card_map] at hLYM_S
      have hL₀_pos : (0 : ℚ) < layerSize P k := by
        exact_mod_cast layerSize_pos_iff_nonempty.mpr hne₀
      have hL₁_pos : (0 : ℚ) < layerSize P (k + 1) := by
        exact_mod_cast layerSize_pos_iff_nonempty.mpr hne₁
      rw [div_add_div _ _ hL₀_pos.ne' hL₁_pos.ne',
        div_le_one₀ (mul_pos hL₀_pos hL₁_pos)] at hLYM_S
      have hmul_nat : A.card * layerSize P (k + 1) + layerSize P k * C.card ≤
          layerSize P k * layerSize P (k + 1) := by exact_mod_cast hLYM_S
      calc A.card * layerSize P (k + 1)
        _ ≤ layerSize P k * layerSize P (k + 1) - layerSize P k * C.card := by omega
        _ = layerSize P k * (B.card + C.card) - layerSize P k * C.card := by rw [hBC_card]
        _ = B.card * layerSize P k := by ring_nf; omega
    · have h0 : layerSize P (k + 1) = 0 := by
        rw [layerSize_def, Finset.card_eq_zero]
        exact Finset.not_nonempty_iff_eq_empty.mp hne₁
      rw [h0, mul_zero]; exact Nat.zero_le _
  · have hA_empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun x _ ↦ hne₀ ⟨x.1, mem_rankLayer_iff.mpr x.2⟩
    rw [hA_empty, Finset.card_empty, zero_mul]; exact Nat.zero_le _

/-- Given `HasTwoLayerLYM P` and `k : ℕ`, there exists a natural-number edge-supported coupling
between rank layers `P_k` and `P_{k+1}` along `x < y` with row sums `layerSize P (k + 1)` and
column sums `layerSize P k`. -/
theorem exists_nat_coupling_of_twoLayerLYM (hLYM : HasTwoLayerLYM P) (k : ℕ) :
    ∃ f : {x : P // posetRank x = k} → {y : P // posetRank y = k + 1} → ℕ,
      (∀ x y, ¬ (x.1 < y.1) → f x y = 0) ∧
      (∀ x, ∑ y, f x y = layerSize P (k + 1)) ∧ (∀ y, ∑ x, f x y = layerSize P k) := by
  have hmatch := (hasTwoLayerLYM_iff_forall_normalizedMatching.mp hLYM) k
  let w₁ : {x : P // posetRank x = k} → ℤ := fun _ ↦ (layerSize P (k + 1) : ℤ)
  let w₂ : {y : P // posetRank y = k + 1} → ℤ := fun _ ↦ (layerSize P k : ℤ)
  have hw₁ : ∀ x, 0 ≤ w₁ x := fun _ ↦ Int.natCast_nonneg _
  have hw₂ : ∀ y, 0 ≤ w₂ y := fun _ ↦ Int.natCast_nonneg _
  obtain ⟨g, hg⟩ := (TauCeti.exists_isEdgeSupportedCoupling_iff
      (R := fun x y ↦ x.1 < y.1) hw₁ hw₂).mpr
    ⟨by simp [w₁, w₂, fintype_card_subtype_posetRank_eq, mul_comm],
      fun A B hAB ↦ by simp only [w₁, w₂, Finset.sum_const, nsmul_eq_mul]; exact_mod_cast
        (hmatch A B hAB)⟩
  refine ⟨fun x y ↦ (g x y).toNat, fun x y hlt ↦ by dsimp; rw [hg.eq_zero_of_not_rel hlt]; rfl,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · have hcon : ∀ y, ((g x y).toNat : ℤ) = g x y := fun y ↦ Int.toNat_of_nonneg (hg.nonneg x y)
    exact_mod_cast (by rw [Nat.cast_sum]; simp only [hcon]; exact hg.sum_right x :
      ((∑ y, (g x y).toNat : ℕ) : ℤ) = (layerSize P (k + 1) : ℤ))
  · have hcon : ∀ x, ((g x y).toNat : ℤ) = g x y := fun x ↦ Int.toNat_of_nonneg (hg.nonneg x y)
    exact_mod_cast (by rw [Nat.cast_sum]; simp only [hcon]; exact hg.sum_left y :
      ((∑ x, (g x y).toNat : ℕ) : ℤ) = (layerSize P k : ℤ))

private lemma card_join_replicate {β : Type*} (n : ℕ) (M : Multiset β) :
    (Multiset.replicate n M).join.card = n * M.card := by
  rw [Multiset.card_join, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]

private lemma filter_join_replicate {β : Type*} (n : ℕ) (M : Multiset β) (p : β → Prop)
    [DecidablePred p] :
    ((Multiset.replicate n M).join.filter p) = (Multiset.replicate n (M.filter p)).join := by
  rw [Multiset.filter_join, Multiset.map_replicate]

private noncomputable def kleitmanLayerChains [DecidableEq P]
    (step : (m : ℕ) → {x : P // posetRank x = m} → {y : P // posetRank y = m + 1} → ℕ) :
    (m : ℕ) → {x : P // posetRank x = m} → Multiset (Finset P)
  | 0, x => {{x.1}}
  | m + 1, y =>
    (Finset.univ : Finset {x : P // posetRank x = m}).val.bind fun x ↦
      (Multiset.replicate (step m x y) ((kleitmanLayerChains step m x).map (insert y.1))).join

private lemma kleitmanLayerChains_mem_spec [DecidableEq P]
    (step : (m : ℕ) → {x : P // posetRank x = m} → {y : P // posetRank y = m + 1} → ℕ)
    (hstep_lt : ∀ m, ∀ x y, step m x y ≠ 0 → x.1 < y.1) :
    ∀ (m : ℕ) (y : {y : P // posetRank y = m}) (c : Finset P),
      c ∈ kleitmanLayerChains step m y →
      IsChain (· ≤ ·) (c : Set P) ∧ y.1 ∈ c ∧ ∀ z ∈ c, z ≤ y.1 := by
  intro m
  induction m with
  | zero =>
    intro y c hc
    rw [kleitmanLayerChains.eq_1, Multiset.mem_singleton] at hc; subst hc
    refine ⟨by simp, Finset.mem_singleton_self y.1, fun z hz ↦ ?_⟩
    rw [Finset.mem_singleton.mp hz]
  | succ m ih =>
    intro y c hc
    rw [kleitmanLayerChains.eq_2, Multiset.mem_bind] at hc; obtain ⟨x, _, hc⟩ := hc
    rw [Multiset.mem_join] at hc; obtain ⟨M, hM, hcM⟩ := hc
    rw [Multiset.mem_replicate] at hM; obtain ⟨hstep_ne, rfl⟩ := hM
    rw [Multiset.mem_map] at hcM; obtain ⟨c', hc', rfl⟩ := hcM
    obtain ⟨hc'_chain, _, hc'_le⟩ := ih x c' hc'
    have hxy : x.1 ≤ y.1 := (hstep_lt m x y hstep_ne).le
    refine ⟨?_, Finset.mem_insert_self y.1 c', fun z hz ↦ ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact Or.inr ((hc'_le b hb).trans hxy)
      · exact Or.inl ((hc'_le a ha).trans hxy)
      · exact hc'_chain ha hb hab
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact (hc'_le z hz).trans hxy

private lemma kleitmanLayerChains_card [DecidableEq P]
    (step : (m : ℕ) → {x : P // posetRank x = m} → {y : P // posetRank y = m + 1} → ℕ)
    (hstep_left : ∀ m, m < rankHeight P →
      ∀ y : {y : P // posetRank y = m + 1}, ∑ x, step m x y = layerSize P m) :
    ∀ m, m ≤ rankHeight P → ∀ y : {y : P // posetRank y = m},
      (kleitmanLayerChains step m y).card = ∏ j ∈ Finset.range m, layerSize P j := by
  intro m
  induction m with
  | zero => intro _ y; rw [kleitmanLayerChains.eq_1]; simp
  | succ m ih =>
    intro hm y
    have hm_lt : m < rankHeight P := by omega
    rw [kleitmanLayerChains.eq_2, Multiset.card_bind]
    have hsum_eq :
        ((Finset.univ : Finset {x : P // posetRank x = m}).val.map
          (Multiset.card ∘ fun x ↦ (Multiset.replicate (step m x y)
            ((kleitmanLayerChains step m x).map (insert y.1))).join)).sum =
        ∑ x : {x : P // posetRank x = m},
          step m x y * ∏ j ∈ Finset.range m, layerSize P j := by
      change ∑ x : {x : P // posetRank x = m}, _ = _
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Function.comp_apply, card_join_replicate, Multiset.card_map, ih hm_lt.le x]
    rw [hsum_eq, ← Finset.sum_mul, hstep_left m hm_lt y, Finset.prod_range_succ, mul_comm]

private lemma kleitmanLayerChains_filter_sum [DecidableEq P]
    (step : (m : ℕ) → {x : P // posetRank x = m} → {y : P // posetRank y = m + 1} → ℕ)
    (hstep_lt : ∀ m, ∀ x y, step m x y ≠ 0 → x.1 < y.1)
    (hstep_right : ∀ m, m < rankHeight P →
      ∀ x : {x : P // posetRank x = m}, ∑ y, step m x y = layerSize P (m + 1))
    (hstep_left : ∀ m, m < rankHeight P →
      ∀ y : {y : P // posetRank y = m + 1}, ∑ x, step m x y = layerSize P m) :
    ∀ (z : P) (d : ℕ), posetRank z + d ≤ rankHeight P →
      (∑ y : {y : P // posetRank y = posetRank z + d},
        ((kleitmanLayerChains step (posetRank z + d) y).filter (z ∈ ·)).card) *
          layerSize P (posetRank z) =
        ∏ j ∈ Finset.range (posetRank z + d + 1), layerSize P j := by
  intro z d
  induction d with
  | zero =>
    intro hz
    let zsub : {y : P // posetRank y = posetRank z + 0} := ⟨z, rfl⟩
    have hsingle : ∀ y : {y : P // posetRank y = posetRank z + 0},
        ((kleitmanLayerChains step (posetRank z + 0) y).filter (z ∈ ·)).card =
          if y = zsub then ∏ j ∈ Finset.range (posetRank z), layerSize P j else 0 := fun y ↦ by
      by_cases hyz : y = zsub
      · subst hyz
        have hfilt : (kleitmanLayerChains step (posetRank z + 0) zsub).filter (z ∈ ·) =
            kleitmanLayerChains step (posetRank z + 0) zsub :=
          Multiset.filter_eq_self.mpr fun c hc ↦
            (kleitmanLayerChains_mem_spec step hstep_lt _ zsub c hc).2.1
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hfilt,
          kleitmanLayerChains_card step hstep_left _ hz zsub, Nat.add_zero]
      · have hne : y.1 ≠ z := fun h ↦ hyz (Subtype.ext h)
        have hfilt : (kleitmanLayerChains step (posetRank z + 0) y).filter (z ∈ ·) = 0 :=
          Multiset.filter_eq_nil.mpr fun c hc hzc ↦ by
            have hle := (kleitmanLayerChains_mem_spec step hstep_lt _ y c hc).2.2 z hzc
            have := posetRank_strictMono (lt_of_le_of_ne hle (Ne.symm hne))
            have hyr := y.2; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hyz h).elim, hfilt, Multiset.card_zero]
    rw [Finset.sum_congr rfl fun y _ ↦ hsingle y, Finset.sum_ite_eq' Finset.univ zsub]
    simp [Nat.add_zero, Finset.prod_range_succ]
  | succ d ih =>
    intro hle
    have hm_lt : posetRank z + d < rankHeight P := by omega
    have ih' := ih hm_lt.le
    let m := posetRank z + d
    have hstep_filter : ∀ y : {y : P // posetRank y = m + 1},
        ((kleitmanLayerChains step (m + 1) y).filter (z ∈ ·)).card =
          ∑ x : {x : P // posetRank x = m},
            step m x y * ((kleitmanLayerChains step m x).filter (z ∈ ·)).card := fun y ↦ by
      have hne_zy : z ≠ y.1 := by intro h; have hyr := y.2; rw [← h] at hyr; omega
      rw [kleitmanLayerChains.eq_2, Multiset.filter_bind, Multiset.card_bind]
      change ∑ x : {x : P // posetRank x = m}, _ = _
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [filter_join_replicate, card_join_replicate, Multiset.filter_map, Multiset.card_map]
      congr 2; refine Multiset.filter_congr fun c _ ↦ ?_; simp [Finset.mem_insert, hne_zy]
    have hsum_eq : ∑ y : {y : P // posetRank y = m + 1},
        ((kleitmanLayerChains step (m + 1) y).filter (z ∈ ·)).card =
        layerSize P (m + 1) *
          ∑ x : {x : P // posetRank x = m},
            ((kleitmanLayerChains step m x).filter (z ∈ ·)).card := by
      simp_rw [hstep_filter]; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hstep_right m hm_lt, ← Finset.mul_sum]
    change (∑ y : {y : P // posetRank y = m + 1},
        ((kleitmanLayerChains step (m + 1) y).filter (z ∈ ·)).card) *
        layerSize P (posetRank z) =
      ∏ j ∈ Finset.range (m + 1 + 1), layerSize P j
    rw [hsum_eq, mul_assoc]; dsimp only [m]; rw [ih']
    conv_rhs => rw [Finset.prod_range_succ]
    rw [mul_comm]

/-- **Kleitman's theorem**: any finite poset satisfying the two-layer LYM property admits a unit
flow. -/
theorem isUnitFlow_of_twoLayerLYM (hLYM : HasTwoLayerLYM P) :
    ∃ 𝒞 : Multiset (Finset P), IsUnitFlow P 𝒞 := by
  classical
  rcases isEmpty_or_nonempty P with hEmpty | hNonempty
  · refine ⟨{∅}, ?_⟩; rw [isUnitFlow_iff_mul_eq_decidable]
    exact ⟨by simp, by simp, fun x ↦ (IsEmpty.false x).elim⟩
  have hcoupl_ex := exists_nat_coupling_of_twoLayerLYM hLYM
  let step : (m : ℕ) → {x : P // posetRank x = m} → {y : P // posetRank y = m + 1} → ℕ :=
    fun m x y ↦ (hcoupl_ex m).choose x y
  have hstep_lt : ∀ m x y, step m x y ≠ 0 → x.1 < y.1 := fun m x y hne ↦
    by_contra fun hnot ↦ hne ((hcoupl_ex m).choose_spec.1 x y hnot)
  have hstep_right : ∀ m, m < rankHeight P →
      ∀ x : {x : P // posetRank x = m}, ∑ y, step m x y = layerSize P (m + 1) :=
    fun m _ x ↦ (hcoupl_ex m).choose_spec.2.1 x
  have hstep_left : ∀ m, m < rankHeight P →
      ∀ y : {y : P // posetRank y = m + 1}, ∑ x, step m x y = layerSize P m :=
    fun m _ y ↦ (hcoupl_ex m).choose_spec.2.2 y
  let h := rankHeight P
  let 𝒞 : Multiset (Finset P) :=
    (Finset.univ : Finset {y : P // posetRank y = h}).val.bind (kleitmanLayerChains step h)
  have h𝒞_card : 𝒞.card = ∏ j ∈ Finset.range (h + 1), layerSize P j := by
    simp only [𝒞, Multiset.card_bind, Function.comp_def]
    change ∑ y : {y : P // posetRank y = h}, (kleitmanLayerChains step h y).card = _
    have hcon : ∑ y : {y : P // posetRank y = h}, (kleitmanLayerChains step h y).card =
        ∑ _y : {y : P // posetRank y = h}, ∏ j ∈ Finset.range h, layerSize P j :=
      Finset.sum_congr rfl fun y _ ↦ kleitmanLayerChains_card step hstep_left h le_rfl y
    rw [hcon, Finset.sum_const, Finset.card_univ, fintype_card_subtype_posetRank_eq,
      smul_eq_mul, Finset.prod_range_succ, mul_comm]
  have hprod_pos : 0 < ∏ j ∈ Finset.range (h + 1), layerSize P j :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      (layerSize_pos_iff_le_rankHeight.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).ne')
  refine ⟨𝒞, ?_⟩; rw [isUnitFlow_iff_mul_eq_decidable]
  refine ⟨(Multiset.card_pos.mp (h𝒞_card ▸ hprod_pos)), fun c hc ↦ ?_, fun z ↦ ?_⟩
  · simp only [𝒞, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and] at hc
    obtain ⟨y, hy⟩ := hc; exact (kleitmanLayerChains_mem_spec step hstep_lt h y c hy).1
  · have hd : posetRank z + (h - posetRank z) = h :=
      Nat.add_sub_of_le (posetRank_le_rankHeight z)
    have hspec := kleitmanLayerChains_filter_sum step hstep_lt hstep_right hstep_left
      z (h - posetRank z) hd.le
    rw [show (𝒞.filter (z ∈ ·)).card = ∑ y : {y : P // posetRank y = h},
        ((kleitmanLayerChains step h y).filter (z ∈ ·)).card from by
      simp [𝒞, Multiset.filter_bind, Multiset.card_bind], h𝒞_card]
    clear h𝒞_card hprod_pos
    generalize h' : posetRank z + (h - posetRank z) = m at hspec hd; subst hd; exact hspec

/-- Every finite poset satisfying the two-layer LYM property is a LYM poset. -/
theorem isLYMPoset_of_twoLayerLYM (hLYM : HasTwoLayerLYM P) : IsLYMPoset P :=
  (isUnitFlow_of_twoLayerLYM hLYM).choose_spec.isLYMPoset

/-- **Kleitman's equivalence**: a finite poset is a LYM poset if and only if it satisfies the
two-layer LYM property. -/
theorem isLYMPoset_iff_hasTwoLayerLYM : IsLYMPoset P ↔ HasTwoLayerLYM P :=
  ⟨IsLYMPoset.hasTwoLayerLYM, isLYMPoset_of_twoLayerLYM⟩

/-- A finite poset is a LYM poset if and only if it admits a unit flow. -/
theorem isLYMPoset_iff_exists_isUnitFlow :
    IsLYMPoset P ↔ ∃ 𝒞 : Multiset (Finset P), IsUnitFlow P 𝒞 :=
  ⟨fun hP ↦ isUnitFlow_of_twoLayerLYM hP.hasTwoLayerLYM, fun ⟨_, h𝒞⟩ ↦ h𝒞.isLYMPoset⟩

end KleitmanUnitFlow

/-! ### Non-vacuity witnesses -/

section Witnesses

@[ext] private structure NonLYMPoset where val : Fin 4 deriving DecidableEq

private instance instFintypeNonLYMPoset : Fintype NonLYMPoset :=
  Fintype.ofEquiv (Fin 4) ⟨NonLYMPoset.mk, NonLYMPoset.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private def nonLYMPosetLe (a b : NonLYMPoset) : Prop :=
  a.val = b.val ∨ (a.val = 0 ∧ b.val ≠ 0) ∨ (a.val = 1 ∧ b.val = 3)

private instance instDecidableRelNonLYMPosetLe : DecidableRel nonLYMPosetLe := fun a b ↦
  inferInstanceAs (Decidable (a.val = b.val ∨ (a.val = 0 ∧ b.val ≠ 0) ∨ (a.val = 1 ∧ b.val = 3)))

private instance instPartialOrderNonLYMPoset : PartialOrder NonLYMPoset where
  le := nonLYMPosetLe
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩; revert hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [nonLYMPosetLe] <;> decide
  le_antisymm a b hab hba := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; revert hab hba
    fin_cases a <;> fin_cases b <;> simp only [nonLYMPosetLe, NonLYMPoset.ext_iff] <;> decide

private instance : DecidableRel ((· ≤ ·) : NonLYMPoset → NonLYMPoset → Prop) :=
  instDecidableRelNonLYMPosetLe

private instance : DecidableRel ((· < ·) : NonLYMPoset → NonLYMPoset → Prop) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

private lemma not_isLYMPoset_nonLYMPoset : ¬ IsLYMPoset NonLYMPoset := by
  intro hLYM
  let r : NonLYMPoset → ℕ := fun x ↦ if x.val = 0 then 0 else if x.val = 3 then 2 else 1
  have hrank : ∀ x : NonLYMPoset, posetRank x = r x := by
    refine posetRank_eq_of_graded r ?_ ?_
    · rintro ⟨x⟩ hmin; fin_cases x
      · rfl
      · exact absurd (hmin (show (⟨0⟩ : NonLYMPoset) ≤ ⟨1⟩ by decide)) (by decide)
      · exact absurd (hmin (show (⟨0⟩ : NonLYMPoset) ≤ ⟨2⟩ by decide)) (by decide)
      · exact absurd (hmin (show (⟨0⟩ : NonLYMPoset) ≤ ⟨3⟩ by decide)) (by decide)
    · rintro ⟨x⟩ ⟨y⟩ ⟨hxy, hcov⟩; fin_cases x <;> fin_cases y <;> first
        | exact absurd hxy (by decide) | rfl
        | exact False.elim (hcov (show (⟨0⟩ : NonLYMPoset) < ⟨1⟩ by decide)
            (show (⟨1⟩ : NonLYMPoset) < ⟨3⟩ by decide))
  have hL1 : layerSize NonLYMPoset 1 = 2 := by
    have hs : rankLayer NonLYMPoset 1 = {⟨1⟩, ⟨2⟩} := by
      ext ⟨x⟩; rw [mem_rankLayer_iff, hrank]; fin_cases x <;> decide
    rw [layerSize_def, hs]; decide
  have hL2 : layerSize NonLYMPoset 2 = 1 := by
    have hs : rankLayer NonLYMPoset 2 = {⟨3⟩} := by
      ext ⟨x⟩; rw [mem_rankLayer_iff, hrank]; fin_cases x <;> decide
    rw [layerSize_def, hs]; decide
  have hanti : IsAntichain (· ≤ ·)
      (({⟨2⟩, ⟨3⟩} : Finset NonLYMPoset) : Set NonLYMPoset) := by
    intro a ha b hb hne hle
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact (hne rfl).elim
  have hineq := hLYM {⟨2⟩, ⟨3⟩} hanti
  rw [Finset.sum_pair (by decide), hrank, hrank] at hineq
  change (1 : ℚ) / layerSize NonLYMPoset 1 + (1 : ℚ) / layerSize NonLYMPoset 2 ≤ 1 at hineq
  rw [hL1, hL2] at hineq; norm_num at hineq

/-- Negative non-tautology witness: a 4-element partial order that is not a LYM poset (and hence
has neither the two-layer LYM property nor a unit flow). -/
theorem exists_not_isLYMPoset :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
      ¬ IsLYMPoset P ∧ ¬ HasTwoLayerLYM P ∧ ¬ ∃ 𝒞 : Multiset (Finset P), IsUnitFlow P 𝒞 :=
  ⟨NonLYMPoset, inferInstance, inferInstance, not_isLYMPoset_nonLYMPoset,
    fun htwo ↦ not_isLYMPoset_nonLYMPoset (isLYMPoset_of_twoLayerLYM htwo),
    fun hflow ↦ not_isLYMPoset_nonLYMPoset (isLYMPoset_iff_exists_isUnitFlow.mpr hflow)⟩

end Witnesses

end Papers.arxiv_2411_01496
