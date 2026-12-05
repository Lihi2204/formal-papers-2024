

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Aragão, João Pedro Marciano, Walner
   Mendonça, "Degree conditions for Ramsey goodness of paths", arXiv:2403.13742,
   https://arxiv.org/abs/2403.13742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
public import Mathlib.Data.Rat.Floor

/-!
# Ramsey Goodness of Paths and the Minimum-Degree Clique–Path Ramsey Conjecture

This module formalizes the foundational definitions, classical background identities, and open
Conjecture 1.3 of Aragão–Marciano–Mendonça, *Degree conditions for Ramsey goodness of paths*
(`arXiv:2403.13742`), Section 1:

1. **Ramsey goodness (`SimpleGraph.IsRamseyGood`)**: A graph $H$ is $K_r$-good if
   $R(K_r, H) = (|V(H)| - 1)(r - 1) + 1$, together with Burr's connected lower bound
   $R(K_r, H) \ge (|V(H)| - 1)(r - 1) + 1$ and Chvátal's tree and path Ramsey goodness theorems
   ($R(K_r, P_t) = (t - 1)(r - 1) + 1$ for $r, t \ge 1$).
2. **Ceiling-fraction arithmetic identity (`SimpleGraph.ceil_div_mul_eq_sub_div`)**:
   $\lceil \frac{k}{k + 1} c \rceil = c - \lfloor \frac{c}{k + 1} \rfloor$ for all
   $c, k \in \mathbb{N}$,
   connecting the ceiling formulation of Conjecture 1.3 and Example 2.2 with the floor formulation
   of Theorem 1.2 at $r = 3$.
3. **Conjecture 1.3**: The open minimum-degree clique–path Ramsey conjecture
   (`SimpleGraph.CliquePathMinDegreeConjectureAt`, `SimpleGraph.CliquePathMinDegreeConjecture`),
   formalized as a `Prop` predicate with universe-polymorphic elimination across arbitrary finite
   vertex types `[Fintype V]`.

## Main declarations

* `SimpleGraph.IsRamseyGood`: predicate asserting $R(K_r, H) = (|V(H)| - 1)(r - 1) + 1$.
* `SimpleGraph.Connected.le_edgeRamseyNumber₂_completeGraph_left`,
  `SimpleGraph.le_edgeRamseyNumber₂_completeGraph_of_connected`: Burr's connected lower bound
  $(|V(H)| - 1)(r - 1) + 1 \le R(K_r, H)$ for $r \ge 1$.
* `SimpleGraph.IsTree.isRamseyGood`, `SimpleGraph.edgeRamseyNumber₂_completeGraph_pathGraph`,
  `SimpleGraph.isRamseyGood_pathGraph`: Chvátal's Ramsey goodness of trees and paths.
* `SimpleGraph.not_isRamseyGood_zero_right`: sharpness of $1 \le r$ in Ramsey goodness.
* `SimpleGraph.ceil_div_mul_eq_sub_div`: exact identity
  `⌈((k : ℚ) / (k + 1)) * c⌉₊ = c - c / (k + 1)`.
* `SimpleGraph.CliquePathMinDegreeConjectureAt`, `SimpleGraph.CliquePathMinDegreeConjecture`,
  `SimpleGraph.CliquePathMinDegreeConjectureAt.isEdgeRamsey₂`,
  `SimpleGraph.cliquePathMinDegreeConjectureAt_iff_forall_fin`:
  Conjecture 1.3.

## Source correspondence

Source file: `main.tex`:
* Lines 162–166 and 201–202 (Ramsey goodness, Burr's lower bound, Chvátal's theorem for trees and
  $P_t$) — `SimpleGraph.IsRamseyGood`,
  `SimpleGraph.Connected.le_edgeRamseyNumber₂_completeGraph_left`,
  `SimpleGraph.le_edgeRamseyNumber₂_completeGraph_of_connected`,
  `SimpleGraph.IsTree.isRamseyGood`, `SimpleGraph.edgeRamseyNumber₂_completeGraph_pathGraph`,
  `SimpleGraph.isRamseyGood_pathGraph`, `SimpleGraph.not_isRamseyGood_zero_right`.
* Lines 232–237 (`\label{conj:main}`, Conjecture 1.3) —
  `SimpleGraph.CliquePathMinDegreeConjectureAt`, `SimpleGraph.CliquePathMinDegreeConjecture`,
  `SimpleGraph.CliquePathMinDegreeConjectureAt.isEdgeRamsey₂`,
  `SimpleGraph.cliquePathMinDegreeConjectureAt_iff_forall_fin`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph

/-! ### 1. Ramsey Goodness and Classical Clique–Tree / Clique–Path Formulas -/

/-- A graph `H` on `W` is Ramsey-good for `K_r` (`⊤ : SimpleGraph (Fin r)`) if
`edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H = (Nat.card W - 1) * (r - 1) + 1`. -/
def IsRamseyGood {W : Type*} (H : SimpleGraph W) (r : ℕ) : Prop :=
  edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H = (Nat.card W - 1) * (r - 1) + 1

/-- Definitional unfolding of `SimpleGraph.IsRamseyGood`. -/
theorem isRamseyGood_def {W : Type*} (H : SimpleGraph W) (r : ℕ) :
    H.IsRamseyGood r =
      (edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H = (Nat.card W - 1) * (r - 1) + 1) := by
  rfl

/-- Characterization of `SimpleGraph.IsRamseyGood` via `edgeRamseyNumber₂`. -/
@[simp, grind =]
theorem isRamseyGood_iff {W : Type*} {H : SimpleGraph W} {r : ℕ} :
    H.IsRamseyGood r ↔
      edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H = (Nat.card W - 1) * (r - 1) + 1 := by
  rfl

/-- Characterization of `SimpleGraph.IsRamseyGood` on a `Fintype` vertex type via
`Fintype.card W`. -/
theorem isRamseyGood_iff_fintype {W : Type*} [Fintype W] {H : SimpleGraph W} {r : ℕ} :
    H.IsRamseyGood r ↔
      edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H = (Fintype.card W - 1) * (r - 1) + 1 := by
  rw [isRamseyGood_iff, Nat.card_eq_fintype_card]

/-- **Burr's connected lower bound.** For every finite connected graph `H` on `W` and every
`1 ≤ r`, `(Nat.card W - 1) * (r - 1) + 1 ≤ edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H`. -/
theorem Connected.le_edgeRamseyNumber₂_completeGraph_left {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.Connected) {r : ℕ} (hr : 1 ≤ r) :
    (Nat.card W - 1) * (r - 1) + 1 ≤ edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H := by
  rw [edgeRamseyNumber₂_comm]
  exact hH.le_edgeRamseyNumber₂_completeGraph hr

/-- `Fintype` form of Burr's connected lower bound
`(Fintype.card W - 1) * (r - 1) + 1 ≤ edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H`. -/
theorem le_edgeRamseyNumber₂_completeGraph_of_connected {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.Connected) {r : ℕ} (hr : 1 ≤ r) :
    (Fintype.card W - 1) * (r - 1) + 1 ≤ edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) H := by
  rw [← Nat.card_eq_fintype_card]
  exact hH.le_edgeRamseyNumber₂_completeGraph_left hr

/-- **Chvátal's tree Ramsey-goodness theorem.** Every finite tree `T` is Ramsey-good for `K_r` for
every `1 ≤ r`. -/
theorem IsTree.isRamseyGood {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) : T.IsRamseyGood r := by
  rw [isRamseyGood_iff, edgeRamseyNumber₂_comm]
  exact hT.edgeRamseyNumber₂_completeGraph hr

/-- **Chvátal's clique–path Ramsey number formula.** For every `1 ≤ t` and `1 ≤ r`,
`edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) = (t - 1) * (r - 1) + 1`. -/
theorem edgeRamseyNumber₂_completeGraph_pathGraph {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) = (t - 1) * (r - 1) + 1 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [edgeRamseyNumber₂_comm, edgeRamseyNumber₂_pathGraph_completeGraph t' hr,
    Nat.add_sub_cancel]

/-- Every nonempty path `pathGraph t` (`1 ≤ t`) is Ramsey-good for `K_r` (`1 ≤ r`). -/
theorem isRamseyGood_pathGraph {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    (pathGraph t).IsRamseyGood r := by
  rw [isRamseyGood_iff, edgeRamseyNumber₂_completeGraph_pathGraph ht hr, Nat.card_fin]

/-- Sharpness of `1 ≤ r` in `IsRamseyGood`: at `r = 0`,
`edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 0)) H` vanishes whereas
`(Nat.card W - 1) * (0 - 1) + 1 = 1`, so no finite graph is Ramsey-good at `r = 0`. -/
theorem not_isRamseyGood_zero_right {W : Type*} [Finite W] (H : SimpleGraph W) :
    ¬ H.IsRamseyGood 0 := by
  rw [isRamseyGood_iff]
  have hzero : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 0)) H = 0 := by
    rw [← Nat.le_zero, edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
    intro C
    exact Or.inl ⟨⟨⟨id, fun {x} ↦ Fin.elim0 x⟩, Function.injective_id⟩⟩
  rw [hzero]
  omega

/-! ### 2. Ceiling-Fraction Identity -/

/-- Exact arithmetic identity `⌈(k / (k + 1)) * c⌉₊ = c - c / (k + 1)` for all `c, k : ℕ`. -/
theorem ceil_div_mul_eq_sub_div (c k : ℕ) :
    ⌈((k : ℚ) / (k + 1)) * (c : ℚ)⌉₊ = c - c / (k + 1) := by
  set q := c / (k + 1)
  set rem := c % (k + 1)
  have hc_eq : c = k * q + q + rem :=
    calc c = (k + 1) * q + rem := (Nat.div_add_mod c (k + 1)).symm
      _ = k * q + q + rem := by ring
  have hrem_lt : rem < k + 1 := Nat.mod_lt c (Nat.succ_pos k)
  set m := c - q
  have hm_eq : m = k * q + rem := by omega
  have hpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hkc0 : k * c = 0 := by
      have hk0 : k * q = 0 := by omega
      have hr0 : rem = 0 := by omega
      rcases mul_eq_zero.mp hk0 with rfl | hq0
      · simp
      · have : c = 0 := by omega
        simp [this]
    have hrat0 : ((k : ℚ) / (k + 1)) * (c : ℚ) = 0 := by
      have : (k : ℚ) * (c : ℚ) = 0 := by exact_mod_cast hkc0
      rw [div_mul_eq_mul_div, this, zero_div]
    rw [hrat0, Nat.ceil_zero, hm0]
  · rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
      have hnat : (m - 1) * (k + 1) < k * c := by
        have hm1 : 1 ≤ m := hm_pos
        zify [hm1]
        rw [hm_eq, hc_eq]
        push_cast
        nlinarith
      exact_mod_cast hnat
    · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have hnat : k * c ≤ m * (k + 1) := by
        rw [hc_eq, hm_eq]
        nlinarith
      exact_mod_cast hnat

/-! ### 3. Minimum-Degree Clique–Path Ramsey Conjecture -/

/-- Minimum-degree clique–path Ramsey conjecture at fixed clique size `r`: for all `t, k : ℕ` and
every finite graph `G` on `V` (`n = Fintype.card V`) with
`(r - 1) * (t - 1) * k < n ≤ (r - 1) * (t - 1) * (k + 1)` and minimum degree at least
`n - ⌈(k / (k + 1)) * ⌈n / (r - 1)⌉₊⌉₊`, `G` is two-color edge-Ramsey for `(K_r, P_t)`. -/
def CliquePathMinDegreeConjectureAt (r : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t k : ℕ},
    (r - 1) * (t - 1) * k < Fintype.card V →
    Fintype.card V ≤ (r - 1) * (t - 1) * (k + 1) →
    Fintype.card V -
        ⌈((k : ℚ) / (k + 1)) * (⌈(Fintype.card V : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ ≤
      G.minDegree →
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t)

/-- Definitional unfolding of `SimpleGraph.CliquePathMinDegreeConjectureAt`. -/
theorem cliquePathMinDegreeConjectureAt_def (r : ℕ) :
    CliquePathMinDegreeConjectureAt r =
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t k : ℕ},
        (r - 1) * (t - 1) * k < Fintype.card V →
        Fintype.card V ≤ (r - 1) * (t - 1) * (k + 1) →
        Fintype.card V -
            ⌈((k : ℚ) / (k + 1)) * (⌈(Fintype.card V : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ ≤
          G.minDegree →
        G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t)) := by
  rfl

/-- Characterization of `SimpleGraph.CliquePathMinDegreeConjectureAt`. -/
@[simp, grind =]
theorem cliquePathMinDegreeConjectureAt_iff {r : ℕ} :
    CliquePathMinDegreeConjectureAt r ↔
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t k : ℕ},
        (r - 1) * (t - 1) * k < Fintype.card V →
        Fintype.card V ≤ (r - 1) * (t - 1) * (k + 1) →
        Fintype.card V -
            ⌈((k : ℚ) / (k + 1)) * (⌈(Fintype.card V : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ ≤
          G.minDegree →
        G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  rfl

/-- The minimum-degree clique–path Ramsey conjecture: `CliquePathMinDegreeConjectureAt r` holds
for every `2 ≤ r`. -/
def CliquePathMinDegreeConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → CliquePathMinDegreeConjectureAt r

/-- Definitional unfolding of `SimpleGraph.CliquePathMinDegreeConjecture`. -/
theorem cliquePathMinDegreeConjecture_def :
    CliquePathMinDegreeConjecture = (∀ r : ℕ, 2 ≤ r → CliquePathMinDegreeConjectureAt r) := by
  rfl

/-- Characterization of `SimpleGraph.CliquePathMinDegreeConjecture`. -/
@[simp, grind =]
theorem cliquePathMinDegreeConjecture_iff :
    CliquePathMinDegreeConjecture ↔ ∀ r : ℕ, 2 ≤ r → CliquePathMinDegreeConjectureAt r := by
  rfl

/-- Universe-polymorphic elimination for `CliquePathMinDegreeConjectureAt r`: transfers the
`Type 0` hypothesis to any finite vertex type `V : Type*` via `Fintype.equivFin V`. -/
theorem CliquePathMinDegreeConjectureAt.isEdgeRamsey₂ {r : ℕ}
    (hconj : CliquePathMinDegreeConjectureAt r) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t k : ℕ}
    (hn_gt : (r - 1) * (t - 1) * k < Fintype.card V)
    (hn_le : Fintype.card V ≤ (r - 1) * (t - 1) * (k + 1))
    (hdeg :
      Fintype.card V -
          ⌈((k : ℚ) / (k + 1)) * (⌈(Fintype.card V : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ ≤
        G.minDegree) :
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let iso : G ≃g G' := Iso.map e G
  have hmin : G'.minDegree = G.minDegree := iso.symm.minDegree_eq
  refine iso.isEdgeRamsey₂_iff.mpr (hconj G' (k := k) ?_ ?_ ?_)
  · simpa [Fintype.card_fin] using hn_gt
  · simpa [Fintype.card_fin] using hn_le
  · simpa [Fintype.card_fin, hmin] using hdeg

/-- Characterization of `CliquePathMinDegreeConjectureAt r` over canonical finite vertex types
`Fin n`. -/
theorem cliquePathMinDegreeConjectureAt_iff_forall_fin {r : ℕ} :
    CliquePathMinDegreeConjectureAt r ↔
      ∀ {n t k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (r - 1) * (t - 1) * k < n →
        n ≤ (r - 1) * (t - 1) * (k + 1) →
        n - ⌈((k : ℚ) / (k + 1)) * (⌈(n : ℚ) / (r - 1)⌉₊ : ℚ)⌉₊ ≤ G.minDegree →
        G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  refine ⟨fun h {n t k} G _ hn_gt hn_le hdeg ↦ ?_, fun h {V} _ G _ {t k} hn_gt hn_le hdeg ↦ ?_⟩
  · refine h G (k := k) ?_ ?_ ?_
    · simpa [Fintype.card_fin] using hn_gt
    · simpa [Fintype.card_fin] using hn_le
    · simpa [Fintype.card_fin] using hdeg
  · classical
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
    let iso : G ≃g G' := Iso.map e G
    have hmin : G'.minDegree = G.minDegree := iso.symm.minDegree_eq
    refine iso.isEdgeRamsey₂_iff.mpr (h G' hn_gt hn_le ?_)
    rwa [hmin]

end SimpleGraph
