module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10620.SmallCycles

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walk Classifications and Subgraph Counts $t_1, t_2$ for Theorem 1

This module formalizes the model-subgraph walk characterizations and exact subgraph counts
$t_1 = 4p_4$ and $t_2 = 3(k-2)p_3$ (Figure 2) toward Theorem 1 of Reimbay Reimbayev,
*"The Lower Bound for Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$
and $\mu=2$"* (`arXiv:2409.10620v1`). The final walk decomposition `walks012210_decomp` and
pentagon count `ten_mul_polyCount_five` live in `PentagonCount.lean`.

## Main declarations

- `pawGraph_walks_iff`, `houseGraph_walks_iff`, `cycleGraph_five_walks_iff`: exact enumeration of
  `0 1 2 2 1 0` closed walks inside the model graphs $T_2$ (paw), $T_1$ (house), and $C_5$.
- `IsUniqueTriangleQuad.t2Count_eq`: $t_2 = 3(k-2)p_3$ (Figure 2 right).
- `IsUniqueTriangleQuad.t1Count_eq`: $t_1 = 4 p_4$ (Figure 2 center).

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Theorem 1 & Figure 2 (`\label{fig2}`, lines 142--173): `pawGraph_walks_iff`,
    `houseGraph_walks_iff`, `cycleGraph_five_walks_iff`, `IsUniqueTriangleQuad.t2Count_eq`,
    `IsUniqueTriangleQuad.t1Count_eq` (with `walks012210_decomp` and `ten_mul_polyCount_five` in
    `PentagonCount.lean`).
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

/-! ### 1. Model Subgraph Isomorphisms and Unique Decompositions of $T_2$ and $T_1$ -/

section WalkClassification

variable {V : Type*}

private def pawAdjB (i j : Fin 4) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 1 && j == 3) || (i == 3 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2)

private lemma pawGraph_adj_eq_pawAdjB (i j : Fin 4) :
    pawGraph.Adj i j ↔ pawAdjB i j = true := by
  fin_cases i <;> fin_cases j <;> decide

private lemma paw_nonadj_cases (x y : Fin 4) (hxy : y ≠ x) (hna : ¬ pawAdjB x y = true) :
    (x = 0 ∧ (y = 2 ∨ y = 3)) ∨ ((x = 2 ∨ x = 3) ∧ y = 0) := by
  fin_cases x <;> fin_cases y <;> revert hxy hna <;> decide

private lemma paw_adj_zero_iff (y : Fin 4) : pawAdjB 0 y = true ↔ y = 1 := by
  fin_cases y <;> decide

private lemma paw_adj_two_iff (y : Fin 4) : pawAdjB 2 y = true ↔ y = 1 ∨ y = 3 := by
  fin_cases y <;> decide

private lemma paw_adj_three_iff (y : Fin 4) : pawAdjB 3 y = true ↔ y = 1 ∨ y = 2 := by
  fin_cases y <;> decide

/-- Exact characterization of `0 1 2 2 1 0` walks in `pawGraph`. -/
theorem pawGraph_walks_iff (a b c d e : Fin 4) :
    (pawGraph.Adj a b ∧ pawGraph.Adj b c ∧ pawGraph.Adj c d ∧ pawGraph.Adj d e ∧ pawGraph.Adj e a ∧
      c ≠ a ∧ ¬ pawGraph.Adj a c ∧ d ≠ a ∧ ¬ pawGraph.Adj a d) ↔
      (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ e = 1) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 2 ∧ e = 1) := by
  simp only [pawGraph_adj_eq_pawAdjB]
  constructor
  · rintro ⟨hab, _, hcd, _, hea, hca, hnac, hda, hnad⟩
    rcases paw_nonadj_cases a c hca hnac with ⟨rfl, hc⟩ | ⟨ha, rfl⟩
    · have hb : b = 1 := (paw_adj_zero_iff b).mp hab
      have he : e = 1 := (paw_adj_zero_iff e).mp (by
        have : pawAdjB 0 e = true := by fin_cases e <;> revert hea <;> decide
        exact this)
      rcases hc with rfl | rfl
      · rcases (paw_adj_two_iff d).mp hcd with rfl | rfl
        · exact absurd rfl hnad
        · exact Or.inl ⟨rfl, hb, rfl, rfl, he⟩
      · rcases (paw_adj_three_iff d).mp hcd with rfl | rfl
        · exact absurd rfl hnad
        · exact Or.inr ⟨rfl, hb, rfl, rfl, he⟩
    · rcases paw_nonadj_cases a d hda hnad with ⟨ha0, _⟩ | ⟨_, rfl⟩
      · rcases ha with rfl | rfl <;> exact absurd ha0 (by decide)
      · exact absurd hcd (by decide)
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩) <;> decide

private def houseAdjB (i j : Fin 5) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 4 && j == 1) || (i == 1 && j == 4) ||
  (i == 4 && j == 2) || (i == 2 && j == 4)

private lemma houseGraph_adj_eq_houseAdjB (i j : Fin 5) :
    houseGraph.Adj i j ↔ houseAdjB i j = true := by
  fin_cases i <;> fin_cases j <;> decide

private lemma house_nonadj_cases (x y : Fin 5) (hxy : y ≠ x) (hna : ¬ houseAdjB x y = true) :
    (x = 0 ∧ (y = 2 ∨ y = 4)) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 0) ∨
    (x = 3 ∧ (y = 1 ∨ y = 4)) ∨ (x = 4 ∧ (y = 0 ∨ y = 3)) := by
  fin_cases x <;> fin_cases y <;> revert hxy hna <;> decide

/-- Exact characterization of `0 1 2 2 1 0` walks in `houseGraph` spanning all 5 vertices
(`b ≠ e`). -/
theorem houseGraph_walks_iff (a b c d e : Fin 5) :
    (houseGraph.Adj a b ∧ houseGraph.Adj b c ∧ houseGraph.Adj c d ∧ houseGraph.Adj d e ∧
      houseGraph.Adj e a ∧ c ≠ a ∧ ¬ houseGraph.Adj a c ∧ d ≠ a ∧ ¬ houseGraph.Adj a d ∧
      b ≠ e) ↔
      (a = 0 ∧ b = 1 ∧ c = 4 ∧ d = 2 ∧ e = 3) ∨
      (a = 0 ∧ b = 3 ∧ c = 2 ∧ d = 4 ∧ e = 1) ∨
      (a = 3 ∧ b = 2 ∧ c = 4 ∧ d = 1 ∧ e = 0) ∨
      (a = 3 ∧ b = 0 ∧ c = 1 ∧ d = 4 ∧ e = 2) ∨
      (a = 4 ∧ b = 1 ∧ c = 0 ∧ d = 3 ∧ e = 2) ∨
      (a = 4 ∧ b = 2 ∧ c = 3 ∧ d = 0 ∧ e = 1) := by
  simp only [houseGraph_adj_eq_houseAdjB]
  constructor
  · rintro ⟨hab, hbc, hcd, hde, hea, hca, hnac, hda, hnad, hbe⟩
    have hc := house_nonadj_cases a c hca hnac
    have hd := house_nonadj_cases a d hda hnad
    fin_cases a
    · have hc' : c = 2 ∨ c = 4 := by fin_cases c <;> revert hc <;> decide
      have hd' : d = 2 ∨ d = 4 := by fin_cases d <;> revert hd <;> decide
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact absurd hcd (by decide)
      · have hb : b = 1 ∨ b = 3 := by fin_cases b <;> revert hab <;> decide
        have he : e = 1 ∨ e = 3 := by fin_cases e <;> revert hea <;> decide
        rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
          first | exact absurd rfl hbe | { revert hbc hde; decide }
      · have hb : b = 1 ∨ b = 3 := by fin_cases b <;> revert hab <;> decide
        have he : e = 1 ∨ e = 3 := by fin_cases e <;> revert hea <;> decide
        rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
          first | exact absurd rfl hbe | { revert hbc hde; decide }
      · exact absurd hcd (by decide)
    · have hc' : c = 3 := by fin_cases c <;> revert hc <;> decide
      have hd' : d = 3 := by fin_cases d <;> revert hd <;> decide
      subst hc'; subst hd'; exact absurd hcd (by decide)
    · have hc' : c = 0 := by fin_cases c <;> revert hc <;> decide
      have hd' : d = 0 := by fin_cases d <;> revert hd <;> decide
      subst hc'; subst hd'; exact absurd hcd (by decide)
    · have hc' : c = 1 ∨ c = 4 := by fin_cases c <;> revert hc <;> decide
      have hd' : d = 1 ∨ d = 4 := by fin_cases d <;> revert hd <;> decide
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact absurd hcd (by decide)
      · have hb : b = 0 ∨ b = 2 := by fin_cases b <;> revert hab <;> decide
        have he : e = 0 ∨ e = 2 := by fin_cases e <;> revert hea <;> decide
        rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
          first | exact absurd rfl hbe | { revert hbc hde; decide }
      · have hb : b = 0 ∨ b = 2 := by fin_cases b <;> revert hab <;> decide
        have he : e = 0 ∨ e = 2 := by fin_cases e <;> revert hea <;> decide
        rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
          first | exact absurd rfl hbe | { revert hbc hde; decide }
      · exact absurd hcd (by decide)
    · have hc' : c = 0 ∨ c = 3 := by fin_cases c <;> revert hc <;> decide
      have hd' : d = 0 ∨ d = 3 := by fin_cases d <;> revert hd <;> decide
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact absurd hcd (by decide)
      · have hb : b = 1 ∨ b = 2 := by fin_cases b <;> revert hab <;> decide
        have he : e = 1 ∨ e = 2 := by fin_cases e <;> revert hea <;> decide
        rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
          first | exact absurd rfl hbe | { revert hbc hde; decide }
      · have hb : b = 1 ∨ b = 2 := by fin_cases b <;> revert hab <;> decide
        have he : e = 1 ∨ e = 2 := by fin_cases e <;> revert hea <;> decide
        rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
          first | exact absurd rfl hbe | { revert hbc hde; decide }
      · exact absurd hcd (by decide)
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩) <;> decide

private lemma cycleFive_adj_iff (x y : Fin 5) :
    (cycleGraph 5).Adj x y ↔ y = x + 1 ∨ y = x + 4 := by
  fin_cases x <;> fin_cases y <;> decide

/-- Exact characterization of `0 1 2 2 1 0` walks in `cycleGraph 5`. -/
theorem cycleGraph_five_walks_iff (a b c d e : Fin 5) :
    ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b c ∧ (cycleGraph 5).Adj c d ∧
      (cycleGraph 5).Adj d e ∧ (cycleGraph 5).Adj e a ∧
      ¬ (cycleGraph 5).Adj a c ∧ ¬ (cycleGraph 5).Adj a d) ↔
      (b = a + 1 ∧ c = a + 2 ∧ d = a + 3 ∧ e = a + 4) ∨
      (b = a + 4 ∧ c = a + 3 ∧ d = a + 2 ∧ e = a + 1) := by
  simp only [cycleFive_adj_iff]
  constructor
  · rintro ⟨hb, hc, hd, he, hea, hnac, hnad⟩
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;>
      fin_cases a <;> revert hea hnac hnad <;> decide
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> fin_cases a <;> decide

private noncomputable def pawGraphIsoInduce [DecidableEq V] {G : SimpleGraph V}
    {u r a b : V} (hur : G.Adj u r) (hra : G.Adj r a) (hrb : G.Adj r b) (hab : G.Adj a b)
    (hna_ua : ¬ G.Adj u a) (hna_ub : ¬ G.Adj u b) :
    pawGraph ≃g G.induce (({u, r, a, b} : Finset V) : Set V) := by
  let S₀ : Finset V := {u, r, a, b}
  have hne_ur : u ≠ r := hur.ne
  have hne_ua : u ≠ a := fun h ↦ hna_ub (h ▸ hab)
  have hne_ub : u ≠ b := fun h ↦ hna_ua (h ▸ hab.symm)
  have hne_ra : r ≠ a := hra.ne
  have hne_rb : r ≠ b := hrb.ne
  have hne_ab : a ≠ b := hab.ne
  let f : Fin 4 ≃ (S₀ : Set V) :=
    { toFun := ![⟨u, by simp [S₀]⟩, ⟨r, by simp [S₀]⟩, ⟨a, by simp [S₀]⟩, ⟨b, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = u then 0 else if x.1 = r then 1 else if x.1 = a then 2 else 3
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [hne_ur.symm, hne_ua.symm, hne_ub.symm, hne_ra.symm, hne_rb.symm, hne_ab.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [hne_ur.symm, hne_ua.symm, hne_ub.symm, hne_ra.symm, hne_rb.symm, hne_ab.symm] }
  change pawGraph ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna_au : ¬ G.Adj a u := fun h ↦ hna_ua h.symm
  have hna_bu : ¬ G.Adj b u := fun h ↦ hna_ub h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, hur, hur.symm, hra, hra.symm, hrb, hrb.symm, hab, hab.symm])
        (by decide)
    | exact iff_of_false (by simp [f, comap_adj, hna_ua, hna_ub, hna_au, hna_bu]) (by decide)

private noncomputable def houseGraphIsoInduce [DecidableEq V] {G : SimpleGraph V}
    {a b c d z : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hna_ac : ¬ G.Adj a c) (hna_bd : ¬ G.Adj b d) (hna_za : ¬ G.Adj z a) (hna_zd : ¬ G.Adj z d)
    (hne_ac : a ≠ c) (hne_bd : b ≠ d) (hne_za : z ≠ a) (hne_zd : z ≠ d) :
    houseGraph ≃g G.induce (({a, b, c, d, z} : Finset V) : Set V) := by
  let S₀ : Finset V := {a, b, c, d, z}
  have hne_ab : a ≠ b := hab.ne
  have hne_ad : a ≠ d := hda.ne.symm
  have hne_bc : b ≠ c := hbc.ne
  have hne_bz : b ≠ z := hzb.ne.symm
  have hne_cd : c ≠ d := hcd.ne
  have hne_cz : c ≠ z := hzc.ne.symm
  let f : Fin 5 ≃ (S₀ : Set V) :=
    { toFun := ![⟨a, by simp [S₀]⟩, ⟨b, by simp [S₀]⟩, ⟨c, by simp [S₀]⟩,
        ⟨d, by simp [S₀]⟩, ⟨z, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = a then 0 else if x.1 = b then 1 else if x.1 = c then 2 else
        if x.1 = d then 3 else 4
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [hne_ab.symm, hne_ac.symm, hne_ad.symm, hne_za,
            hne_bc.symm, hne_bd.symm, hne_bz.symm, hne_cd.symm, hne_cz.symm, hne_zd]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp [hne_ab.symm, hne_ac.symm, hne_ad.symm, hne_za,
            hne_bc.symm, hne_bd.symm, hne_bz.symm, hne_cd.symm, hne_cz.symm, hne_zd] }
  change houseGraph ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna_ca : ¬ G.Adj c a := fun h ↦ hna_ac h.symm
  have hna_db : ¬ G.Adj d b := fun h ↦ hna_bd h.symm
  have hna_az : ¬ G.Adj a z := fun h ↦ hna_za h.symm
  have hna_dz : ¬ G.Adj d z := fun h ↦ hna_zd h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hda, hda.symm,
          hzb, hzb.symm, hzc, hzc.symm]) (by decide)
    | exact iff_of_false (by
        simp [f, comap_adj, hna_ac, hna_ca, hna_bd, hna_db, hna_za, hna_az, hna_zd, hna_dz])
        (by decide)

private noncomputable def cycleFiveIsoInduce [DecidableEq V] {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hna02 : ¬ G.Adj v₀ v₂) (hna03 : ¬ G.Adj v₀ v₃)
    (hna13 : ¬ G.Adj v₁ v₃) (hna14 : ¬ G.Adj v₁ v₄) (hna24 : ¬ G.Adj v₂ v₄)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne24 : v₂ ≠ v₄) :
    cycleGraph 5 ≃g G.induce (({v₀, v₁, v₂, v₃, v₄} : Finset V) : Set V) := by
  let S₀ : Finset V := {v₀, v₁, v₂, v₃, v₄}
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne04 : v₀ ≠ v₄ := h40.ne.symm
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  let f : Fin 5 ≃ (S₀ : Set V) :=
    { toFun := ![⟨v₀, by simp [S₀]⟩, ⟨v₁, by simp [S₀]⟩, ⟨v₂, by simp [S₀]⟩,
        ⟨v₃, by simp [S₀]⟩, ⟨v₄, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = v₀ then 0 else if x.1 = v₁ then 1 else if x.1 = v₂ then 2 else
        if x.1 = v₃ then 3 else 4
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [hne01.symm, hne02.symm, hne03.symm, hne04.symm,
            hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp [hne01.symm, hne02.symm, hne03.symm, hne04.symm,
            hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm] }
  change cycleGraph 5 ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna20 : ¬ G.Adj v₂ v₀ := fun h ↦ hna02 h.symm
  have hna30 : ¬ G.Adj v₃ v₀ := fun h ↦ hna03 h.symm
  have hna31 : ¬ G.Adj v₃ v₁ := fun h ↦ hna13 h.symm
  have hna41 : ¬ G.Adj v₄ v₁ := fun h ↦ hna14 h.symm
  have hna42 : ¬ G.Adj v₄ v₂ := fun h ↦ hna24 h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, h01, h01.symm, h12, h12.symm, h23, h23.symm,
          h34, h34.symm, h40, h40.symm]) (by decide)
    | exact iff_of_false (by
        simp [f, comap_adj, hna02, hna20, hna03, hna30, hna13, hna31,
          hna14, hna41, hna24, hna42]) (by decide)

/-- Under `IsUniqueTriangleQuad`, a pendant neighbor `u ∉ T` of `r ∈ T` (`T` a triangle) is
non-adjacent to the other two vertices of `T`. -/
private lemma not_adj_pendant_of_triangle [DecidableEq V] {G : SimpleGraph V}
    (hG : IsUniqueTriangleQuad G)
    {a b c r u : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hr : r ∈ ({a, b, c} : Finset V)) (huT : u ∉ ({a, b, c} : Finset V)) (hru : G.Adj r u) :
    ∀ y ∈ ({a, b, c} : Finset V), y ≠ r → ¬ G.Adj u y := by
  intro y hy hyr huy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr hy huT
  push Not at huT
  rcases hr with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hyr
  · have h1 := hG.uniqueTrianglePartner_eq hab hac hbc
    have h2 := hG.uniqueTrianglePartner_eq hab hru huy.symm
    exact huT.2.2 (h2.trans h1.symm)
  · have h1 := hG.uniqueTrianglePartner_eq hac hab hbc.symm
    have h2 := hG.uniqueTrianglePartner_eq hac hru huy.symm
    exact huT.2.1 (h2.trans h1.symm)
  · have h1 := hG.uniqueTrianglePartner_eq hab hac hbc
    have h2 := hG.uniqueTrianglePartner_eq hab huy.symm hru
    exact huT.2.2 (h2.trans h1.symm)
  · exact absurd rfl hyr
  · have h1 := hG.uniqueTrianglePartner_eq hbc hab.symm hac.symm
    have h2 := hG.uniqueTrianglePartner_eq hbc hru huy.symm
    exact huT.1 (h2.trans h1.symm)
  · have h1 := hG.uniqueTrianglePartner_eq hac hab hbc.symm
    have h2 := hG.uniqueTrianglePartner_eq hac huy.symm hru
    exact huT.2.1 (h2.trans h1.symm)
  · have h1 := hG.uniqueTrianglePartner_eq hbc hab.symm hac.symm
    have h2 := hG.uniqueTrianglePartner_eq hbc huy.symm hru
    exact huT.1 (h2.trans h1.symm)
  · exact absurd rfl hyr

/-- Canonical decomposition of any induced `pawGraph` in `G`. -/
private lemma pawGraph_unique_decomp [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {S : Finset V} (hcard : S.card = 4)
    (φ : pawGraph ≃g G.induce (S : Set V)) :
    let u := (φ 0).1
    let r := (φ 1).1
    let T : Finset V := {(φ 1).1, (φ 2).1, (φ 3).1}
    T ∈ G.cliqueFinset 3 ∧ r ∈ T ∧ u ∈ G.neighborFinset r \ T ∧ insert u T = S ∧
      ∀ (T' : Finset V) (r' u' : V),
        T' ∈ G.cliqueFinset 3 → r' ∈ T' → u' ∈ G.neighborFinset r' \ T' →
        insert u' T' = S → T' = T ∧ r' = r ∧ u' = u := by
  intro u r T
  have hinj : Function.Injective (fun i : Fin 4 ↦ (φ i).1) :=
    Subtype.val_injective.comp φ.injective
  have hadj_iff : ∀ i j : Fin 4, G.Adj (φ i).1 (φ j).1 ↔ pawGraph.Adj i j := fun i j ↦
    φ.map_adj_iff (v := i) (w := j)
  have hS_eq : S = Finset.univ.image (fun i : Fin 4 ↦ (φ i).1) := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (φ i).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]
  have hT_mem : T ∈ G.cliqueFinset 3 := by
    rw [mem_cliqueFinset_iff, is3Clique_iff]
    exact ⟨(φ 1).1, (φ 2).1, (φ 3).1,
      (hadj_iff 1 2).mpr (by decide), (hadj_iff 1 3).mpr (by decide),
      (hadj_iff 2 3).mpr (by decide), rfl⟩
  have hu_mem : u ∈ G.neighborFinset r \ T := by
    rw [Finset.mem_sdiff, mem_neighborFinset]
    refine ⟨(hadj_iff 1 0).mpr (by decide), ?_⟩
    simp only [T, u, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact (by decide : (0 : Fin 4) ≠ 1) (hinj h)
    · exact (by decide : (0 : Fin 4) ≠ 2) (hinj h)
    · exact (by decide : (0 : Fin 4) ≠ 3) (hinj h)
  have hins : insert u T = S := by
    rw [hS_eq]
    ext x
    simp only [T, u, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  refine ⟨hT_mem, by simp [T, r], hu_mem, hins, ?_⟩
  intro T' r' u' hT' hr' hu' hins'
  have hdeg_in : ∀ x ∈ S, (S.filter (G.Adj x)).card = 1 ↔ x = u := by
    intro x hx
    rw [hS_eq, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have hfilt : (S.filter (G.Adj (φ i).1)) =
        (Finset.univ.filter fun j : Fin 4 ↦ pawGraph.Adj i j).image (fun j ↦ (φ j).1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hyS, hxy⟩
        rw [hS_eq, Finset.mem_image] at hyS
        obtain ⟨j, _, rfl⟩ := hyS
        exact ⟨j, (hadj_iff i j).mp hxy, rfl⟩
      · rintro ⟨j, hij, rfl⟩
        exact ⟨(φ j).2, (hadj_iff i j).mpr hij⟩
    rw [hfilt, Finset.card_image_of_injective _ hinj]
    refine ⟨fun hc ↦ ?_, fun hEq ↦ ?_⟩
    · have hi0 : i = 0 := by fin_cases i <;> revert hc <;> decide
      subst hi0; rfl
    · have hi0 : i = 0 := hinj hEq
      subst hi0; decide
  have hu'_in_S : u' ∈ S := by rw [← hins']; exact Finset.mem_insert_self u' T'
  have hu'_deg1 : (S.filter (G.Adj u')).card = 1 := by
    rw [mem_cliqueFinset_iff, is3Clique_iff] at hT'
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hT'
    rw [Finset.mem_sdiff, mem_neighborFinset] at hu'
    have hna := not_adj_pendant_of_triangle hG hab hac hbc hr' hu'.2 hu'.1
    have hfilt : (S.filter (G.Adj u')) = {r'} := by
      ext y
      rw [← hins']
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, huy⟩
        rcases hy with rfl | hyT
        · exact absurd huy G.irrefl
        · by_contra hyr
          exact hna y (by simp [hyT]) hyr huy
      · rintro rfl
        exact ⟨Or.inr (by simpa using hr'), hu'.1.symm⟩
    rw [hfilt, Finset.card_singleton]
  have hu'_eq : u' = u := (hdeg_in u' hu'_in_S).mp hu'_deg1
  have hu_not_T : u ∉ T := (Finset.mem_sdiff.mp hu_mem).2
  have hu'_not_T' : u' ∉ T' := (Finset.mem_sdiff.mp hu').2
  have hT'_eq : T' = T := by
    have h1 : S.erase u' = T' := by rw [← hins', Finset.erase_insert hu'_not_T']
    have h2 : S.erase u = T := by rw [← hins, Finset.erase_insert hu_not_T]
    rw [← h1, hu'_eq, h2]
  have hr'_eq : r' = r := by
    have hr'_in : r' ∈ S.filter (G.Adj u) := by
      rw [Finset.mem_filter, ← hu'_eq, ← hins']
      exact ⟨Finset.mem_insert_of_mem hr',
        ((mem_neighborFinset G r' u').mp (Finset.mem_sdiff.mp hu').1).symm⟩
    have hr_in : r ∈ S.filter (G.Adj u) := by
      rw [Finset.mem_filter, ← hins]
      exact ⟨Finset.mem_insert_of_mem (by simp [T, r]),
        ((mem_neighborFinset G r u).mp (Finset.mem_sdiff.mp hu_mem).1).symm⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
      ((hdeg_in u (hins ▸ Finset.mem_insert_self u T)).mpr rfl)
    rw [hw, Finset.mem_singleton] at hr'_in hr_in
    exact hr'_in.trans hr_in.symm
  exact ⟨hT'_eq, hr'_eq, hu'_eq⟩

/-- Count of `T₂` subgraphs: `t₂ = 3 * (k - 2) * p₃`. -/
theorem IsUniqueTriangleQuad.t2Count_eq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    t2Count G = 3 * (k - 2) * polyCount G 3 := by
  classical
  let P4_paw := ((Finset.univ : Finset V).powersetCard 4).filter
    fun S : Finset V ↦ Nonempty (pawGraph ≃g G.induce (S : Set V))
  let Triples := (G.cliqueFinset 3).biUnion fun T ↦
    T.biUnion fun r ↦ (G.neighborFinset r \ T).image fun u ↦ (T, r, u)
  have htriples_card : Triples.card = 3 * (k - 2) * polyCount G 3 := by
    have hdT : ((G.cliqueFinset 3 : Set (Finset V))).PairwiseDisjoint (fun T ↦
        T.biUnion fun r ↦ (G.neighborFinset r \ T).image fun u ↦ (T, r, u)) := by
      intro T₁ _ T₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
      obtain ⟨_, _, _, _, rfl⟩ := hx₁
      obtain ⟨_, _, _, _, h12⟩ := hx₂
      exact hne (Prod.mk.inj h12).1.symm
    rw [Finset.card_biUnion hdT]
    have hsumT : ∀ T ∈ G.cliqueFinset 3,
        (T.biUnion fun r ↦ (G.neighborFinset r \ T).image fun u ↦ (T, r, u)).card =
          3 * (k - 2) := by
      intro T hT
      rw [mem_cliqueFinset_iff, is3Clique_iff] at hT
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hT
      have hdR : (({a, b, c} : Finset V) : Set V).PairwiseDisjoint (fun r ↦
          (G.neighborFinset r \ {a, b, c}).image fun u ↦ (({a, b, c} : Finset V), r, u)) := by
        intro r₁ _ r₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image] at hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := hx₁
        obtain ⟨_, _, h12⟩ := hx₂
        exact hne (Prod.mk.inj (Prod.mk.inj h12).2).1.symm
      rw [Finset.card_biUnion hdR]
      have hcard_r : ∀ r ∈ ({a, b, c} : Finset V),
          ((G.neighborFinset r \ {a, b, c}).image fun u ↦
            (({a, b, c} : Finset V), r, u)).card = k - 2 := by
        intro r hr
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with hr_a | hr_b | hr_c
        · subst r
          have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · rw [SimpleGraph.mem_neighborFinset]; exact hab
            · rw [SimpleGraph.mem_neighborFinset]; exact hac
          have hsdiff : G.neighborFinset a \ {a, b, c} = G.neighborFinset a \ {b, c} := by
            ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩,
              fun ⟨h1, h3, h4⟩ ↦ ⟨h1, h1.ne.symm, h3, h4⟩⟩
          rw [hsdiff, Finset.card_sdiff_of_subset hsub, Finset.card_pair hbc.ne,
            G.card_neighborFinset_eq_degree, hreg a]
        · subst r
          have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset b := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · rw [SimpleGraph.mem_neighborFinset]; exact hab.symm
            · rw [SimpleGraph.mem_neighborFinset]; exact hbc
          have hsdiff : G.neighborFinset b \ {a, b, c} = G.neighborFinset b \ {a, c} := by
            ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩,
              fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, h1.ne.symm, h4⟩⟩
          rw [hsdiff, Finset.card_sdiff_of_subset hsub, Finset.card_pair hac.ne,
            G.card_neighborFinset_eq_degree, hreg b]
        · subst r
          have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset c := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · rw [SimpleGraph.mem_neighborFinset]; exact hac.symm
            · rw [SimpleGraph.mem_neighborFinset]; exact hbc.symm
          have hsdiff : G.neighborFinset c \ {a, b, c} = G.neighborFinset c \ {a, b} := by
            ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩,
              fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, h1.ne.symm⟩⟩
          rw [hsdiff, Finset.card_sdiff_of_subset hsub, Finset.card_pair hab.ne,
            G.card_neighborFinset_eq_degree, hreg c]
      rw [Finset.sum_congr rfl hcard_r, Finset.sum_const,
        Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
        Finset.card_pair hbc.ne, smul_eq_mul]
    rw [Finset.sum_congr rfl hsumT, Finset.sum_const, smul_eq_mul,
      polyCount_three_eq_card_cliqueFinset]
    ring
  rw [t2Count_def, inducedSubgraphCount_def, Fintype.card_fin]
  change P4_paw.card = _
  rw [← htriples_card]
  have hmem_map : ∀ (x : Finset V × V × V), x ∈ Triples →
      insert x.2.2 x.1 ∈ P4_paw := by
    intro ⟨T, r, u⟩ hx
    simp only [Triples, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
      mem_neighborFinset, Prod.mk.injEq] at hx
    obtain ⟨T', hT', r', hr', u', ⟨hru, huT⟩, hTeq, hreq, hueq⟩ := hx
    subst T'; subst r'; subst u'
    rw [mem_cliqueFinset_iff, is3Clique_iff] at hT'
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hT'
    have hna_rest := not_adj_pendant_of_triangle hG hab hac hbc hr' huT hru
    simp only [P4_paw, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    have hcardT : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hbc.ne]
    refine ⟨by rw [Finset.card_insert_of_notMem huT, hcardT], ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with hr_a | hr_b | hr_c
    · subst r
      exact ⟨pawGraphIsoInduce hru.symm hab hac hbc
        (hna_rest b (by simp) hab.ne.symm) (hna_rest c (by simp) hac.ne.symm)⟩
    · subst r
      have hS_eq : insert u ({a, b, c} : Finset V) = {u, b, a, c} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hS_eq]
      exact ⟨pawGraphIsoInduce hru.symm hab.symm hbc hac
        (hna_rest a (by simp) hab.ne) (hna_rest c (by simp) hbc.ne.symm)⟩
    · subst r
      have hS_eq : insert u ({a, b, c} : Finset V) = {u, c, a, b} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hS_eq]
      exact ⟨pawGraphIsoInduce hru.symm hac.symm hbc.symm hab
        (hna_rest a (by simp) hac.ne) (hna_rest b (by simp) hbc.ne)⟩
  refine (Finset.card_bij (t := P4_paw) (fun (x : Finset V × V × V) _ ↦ insert x.2.2 x.1)
    hmem_map ?_ ?_).symm
  · intro ⟨T₁, r₁, u₁⟩ hx₁ ⟨T₂, r₂, u₂⟩ hx₂ hEq
    have hS_mem := hmem_map (T₁, r₁, u₁) hx₁
    simp only [P4_paw, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hS_mem
    obtain ⟨hcardS, ⟨φ⟩⟩ := hS_mem
    have hd := (pawGraph_unique_decomp hG hcardS φ).2.2.2.2
    simp only [Triples, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
      mem_neighborFinset, Prod.mk.injEq] at hx₁ hx₂
    obtain ⟨T₁', hT₁, r₁', hr₁, u₁', ⟨hru₁, huT₁⟩, hT1e, hr1e, hu1e⟩ := hx₁
    obtain ⟨T₂', hT₂, r₂', hr₂, u₂', ⟨hru₂, huT₂⟩, hT2e, hr2e, hu2e⟩ := hx₂
    subst T₁'; subst r₁'; subst u₁'; subst T₂'; subst r₂'; subst u₂'
    have h1 := hd T₁ r₁ u₁ hT₁ hr₁
      (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hru₁, huT₁⟩) rfl
    have h2 := hd T₂ r₂ u₂ hT₂ hr₂
      (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hru₂, huT₂⟩) hEq.symm
    exact Prod.ext (h1.1.trans h2.1.symm) (Prod.ext (h1.2.1.trans h2.2.1.symm)
      (h1.2.2.trans h2.2.2.symm))
  · intro S hS
    simp only [P4_paw, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hS
    obtain ⟨hcardS, ⟨φ⟩⟩ := hS
    obtain ⟨hT, hr, hu, hins, _⟩ := pawGraph_unique_decomp hG hcardS φ
    refine ⟨({(φ 1).1, (φ 2).1, (φ 3).1}, (φ 1).1, (φ 0).1), ?_, hins⟩
    simp only [Triples, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    exact ⟨_, hT, _, hr, _, hu, rfl, rfl, rfl⟩

/-- Canonical decomposition of any induced `houseGraph` in `G`. -/
private lemma houseGraph_unique_decomp [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {S : Finset V} (hcard : S.card = 5)
    (φ : houseGraph ≃g G.induce (S : Set V)) :
    let Q : Finset V := {(φ 0).1, (φ 1).1, (φ 2).1, (φ 3).1}
    let e : Sym2 V := s((φ 1).1, (φ 2).1)
    let z : V := (φ 4).1
    Q.card = 4 ∧ Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) ∧
      e ∈ G.edgeFinset ∧ (∀ x ∈ e, x ∈ Q) ∧ z ∉ Q ∧ insert z Q = S ∧
      ∀ (Q' : Finset V) (e' : Sym2 V) (z' : V),
        Q'.card = 4 → Nonempty (cycleGraph 4 ≃g G.induce (Q' : Set V)) →
        e' ∈ G.edgeFinset → (∀ x ∈ e', x ∈ Q') → z' ∉ Q' →
        (∀ x ∈ e', G.Adj z' x) → insert z' Q' = S →
        Q' = Q ∧ e' = e ∧ z' = z := by
  intro Q e z
  have hinj : Function.Injective (fun i : Fin 5 ↦ (φ i).1) :=
    Subtype.val_injective.comp φ.injective
  have hadj_iff : ∀ i j : Fin 5, G.Adj (φ i).1 (φ j).1 ↔ houseGraph.Adj i j := fun i j ↦
    φ.map_adj_iff (v := i) (w := j)
  have hS_eq : S = Finset.univ.image (fun i : Fin 5 ↦ (φ i).1) := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (φ i).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]
  have hz_not_Q : z ∉ Q := by
    simp only [Q, z, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h)
    · exact (by decide : (4 : Fin 5) ≠ 0) (hinj h)
    · exact (by decide : (4 : Fin 5) ≠ 1) (hinj h)
    · exact (by decide : (4 : Fin 5) ≠ 2) (hinj h)
    · exact (by decide : (4 : Fin 5) ≠ 3) (hinj h)
  have hins : insert z Q = S := by
    rw [hS_eq]
    ext x
    simp only [Q, z, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  have hQ_card : Q.card = 4 := by
    rw [← hins, Finset.card_insert_of_notMem hz_not_Q] at hcard
    omega
  have hQ_iso : Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) := by
    let g : Fin 4 ≃ (Q : Set V) :=
      { toFun := ![⟨(φ 0).1, by simp [Q]⟩, ⟨(φ 1).1, by simp [Q]⟩,
          ⟨(φ 2).1, by simp [Q]⟩, ⟨(φ 3).1, by simp [Q]⟩]
        invFun := fun x ↦
          if x.1 = (φ 0).1 then 0 else if x.1 = (φ 1).1 then 1 else
          if x.1 = (φ 2).1 then 2 else 3
        left_inv := fun i ↦ by
          have h01 : (φ 1).1 ≠ (φ 0).1 := hinj.ne (by decide)
          have h02 : (φ 2).1 ≠ (φ 0).1 := hinj.ne (by decide)
          have h03 : (φ 3).1 ≠ (φ 0).1 := hinj.ne (by decide)
          have h12 : (φ 2).1 ≠ (φ 1).1 := hinj.ne (by decide)
          have h13 : (φ 3).1 ≠ (φ 1).1 := hinj.ne (by decide)
          have h23 : (φ 3).1 ≠ (φ 2).1 := hinj.ne (by decide)
          fin_cases i <;> simp [h01, h02, h03, h12, h13, h23]
        right_inv := fun ⟨x, hx⟩ ↦ by
          have h01 : (φ 1).1 ≠ (φ 0).1 := hinj.ne (by decide)
          have h02 : (φ 2).1 ≠ (φ 0).1 := hinj.ne (by decide)
          have h03 : (φ 3).1 ≠ (φ 0).1 := hinj.ne (by decide)
          have h12 : (φ 2).1 ≠ (φ 1).1 := hinj.ne (by decide)
          have h13 : (φ 3).1 ≠ (φ 1).1 := hinj.ne (by decide)
          have h23 : (φ 3).1 ≠ (φ 2).1 := hinj.ne (by decide)
          simp only [Q, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp [h01, h02, h03, h12, h13, h23] }
    refine ⟨g, fun {i j} ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | exact iff_of_true (by
          simp [g, comap_adj, (hadj_iff _ _).mpr (by decide : houseGraph.Adj 0 1),
            (hadj_iff _ _).mpr (by decide : houseGraph.Adj 1 0),
            (hadj_iff _ _).mpr (by decide : houseGraph.Adj 1 2),
            (hadj_iff _ _).mpr (by decide : houseGraph.Adj 2 1),
            (hadj_iff _ _).mpr (by decide : houseGraph.Adj 2 3),
            (hadj_iff _ _).mpr (by decide : houseGraph.Adj 3 2),
            (hadj_iff _ _).mpr (by decide : houseGraph.Adj 3 0),
            (hadj_iff _ _).mpr (by decide : houseGraph.Adj 0 3)]) (by decide)
      | exact iff_of_false (by
          simp [g, comap_adj,
            mt (hadj_iff 0 2).mp (by decide : ¬ houseGraph.Adj 0 2),
            mt (hadj_iff 2 0).mp (by decide : ¬ houseGraph.Adj 2 0),
            mt (hadj_iff 1 3).mp (by decide : ¬ houseGraph.Adj 1 3),
            mt (hadj_iff 3 1).mp (by decide : ¬ houseGraph.Adj 3 1)]) (by decide)
  have he_mem : e ∈ G.edgeFinset :=
    (mem_edgeFinset).mpr ((hadj_iff 1 2).mpr (by decide))
  refine ⟨hQ_card, hQ_iso, he_mem, fun x hx ↦ ?_, hz_not_Q, hins, ?_⟩
  · simp only [e, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp [Q]
  · intro Q' e' z' hQ'c ⟨ψ⟩ he' he'Q hz'Q hz'e' hins'
    have hapex : ∀ x ∈ S,
        ((S.filter (G.Adj x)).card = 2 ∧
          ∃ a b, a ∈ S.filter (G.Adj x) ∧ b ∈ S.filter (G.Adj x) ∧ G.Adj a b) ↔ x = z := by
      intro x hx
      rw [hS_eq, Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      have hfilt : (S.filter (G.Adj (φ i).1)) =
          (Finset.univ.filter fun j : Fin 5 ↦ houseGraph.Adj i j).image (fun j ↦ (φ j).1) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hyS, hxy⟩
          rw [hS_eq, Finset.mem_image] at hyS
          obtain ⟨j, _, rfl⟩ := hyS
          exact ⟨j, (hadj_iff i j).mp hxy, rfl⟩
        · rintro ⟨j, hij, rfl⟩
          exact ⟨(φ j).2, (hadj_iff i j).mpr hij⟩
      rw [hfilt, Finset.card_image_of_injective _ hinj]
      constructor
      · rintro ⟨hdeg2, a, b, ha, hb, hab⟩
        rw [Finset.mem_image] at ha hb
        obtain ⟨j₁, hj1_mem, rfl⟩ := ha
        obtain ⟨j₂, hj2_mem, rfl⟩ := hb
        have hj1 : houseGraph.Adj i j₁ := (Finset.mem_filter.mp hj1_mem).2
        have hj2 : houseGraph.Adj i j₂ := (Finset.mem_filter.mp hj2_mem).2
        have hj12 : houseGraph.Adj j₁ j₂ := (hadj_iff j₁ j₂).mp hab
        have hi4 : i = 4 :=
          (by decide :
            ∀ i j₁ j₂ : Fin 5, (Finset.univ.filter (houseGraph.Adj i)).card = 2 →
              houseGraph.Adj i j₁ → houseGraph.Adj i j₂ →
              houseGraph.Adj j₁ j₂ → i = 4) i j₁ j₂ hdeg2 hj1 hj2 hj12
        subst hi4; rfl
      · intro hEq
        have hi4 : i = 4 := hinj hEq
        subst hi4
        refine ⟨by decide, (φ 1).1, (φ 2).1, ?_, ?_, (hadj_iff 1 2).mpr (by decide)⟩
        · exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩
        · exact Finset.mem_image.mpr ⟨2, by decide, rfl⟩
    induction e' using Sym2.ind with | _ a' b' =>
    rw [mem_edgeFinset] at he'
    have ha'Q : a' ∈ Q' := he'Q a' (Sym2.mem_mk_left a' b')
    have hb'Q : b' ∈ Q' := he'Q b' (Sym2.mem_mk_right a' b')
    have hz'a' : G.Adj z' a' := hz'e' a' (Sym2.mem_mk_left a' b')
    have hz'b' : G.Adj z' b' := hz'e' b' (Sym2.mem_mk_right a' b')
    have hz'_not_Q_rest : ∀ y ∈ Q', y ≠ a' → y ≠ b' → ¬ G.Adj z' y := by
      intro y hyQ hya hyb hz'y
      have hinjψ : Function.Injective (fun i : Fin 4 ↦ (ψ i).1) :=
        Subtype.val_injective.comp ψ.injective
      have hQ'_eq : Q' = Finset.univ.image (fun i : Fin 4 ↦ (ψ i).1) := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
        · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (ψ i).2
        · rw [Finset.card_image_of_injective _ hinjψ, Finset.card_fin, hQ'c]
      rw [hQ'_eq, Finset.mem_image] at ha'Q hb'Q hyQ
      obtain ⟨ia, _, hia⟩ := ha'Q
      obtain ⟨ib, _, hib⟩ := hb'Q
      obtain ⟨iy, _, hiy⟩ := hyQ
      have he'_ψ : G.Adj (ψ ia).1 (ψ ib).1 := hia ▸ hib ▸ he'
      have hz'a'_ψ : G.Adj z' (ψ ia).1 := hia ▸ hz'a'
      have hz'b'_ψ : G.Adj z' (ψ ib).1 := hib ▸ hz'b'
      have hz'y_ψ : G.Adj z' (ψ iy).1 := hiy ▸ hz'y
      have hadj_ab : (cycleGraph 4).Adj ia ib := ψ.map_adj_iff.mp he'_ψ
      have hya' : iy ≠ ia :=
        fun h ↦ hya (hiy.symm.trans ((congrArg (fun k : Fin 4 ↦ (ψ k).1) h).trans hia))
      have hyb' : iy ≠ ib :=
        fun h ↦ hyb (hiy.symm.trans ((congrArg (fun k : Fin 4 ↦ (ψ k).1) h).trans hib))
      have hcases : (¬ (cycleGraph 4).Adj ia iy ∧ ∃ iw : Fin 4, iw ≠ ib ∧
          (cycleGraph 4).Adj ia iw ∧ (cycleGraph 4).Adj iy iw) ∨
          (¬ (cycleGraph 4).Adj ib iy ∧ ∃ iw : Fin 4, iw ≠ ia ∧
          (cycleGraph 4).Adj ib iw ∧ (cycleGraph 4).Adj iy iw) :=
        (by decide : ∀ ia ib iy : Fin 4, (cycleGraph 4).Adj ia ib → iy ≠ ia → iy ≠ ib →
          (¬ (cycleGraph 4).Adj ia iy ∧ ∃ iw : Fin 4, iw ≠ ib ∧
            (cycleGraph 4).Adj ia iw ∧ (cycleGraph 4).Adj iy iw) ∨
          (¬ (cycleGraph 4).Adj ib iy ∧ ∃ iw : Fin 4, iw ≠ ia ∧
            (cycleGraph 4).Adj ib iw ∧ (cycleGraph 4).Adj iy iw)) ia ib iy hadj_ab hya' hyb'
      rcases hcases with ⟨hna_ay, iw, hiwb, haw, hyw⟩ | ⟨hna_by, iw, hiwa, hbw, hyw⟩
      · have hne_ay : (ψ ia).1 ≠ (ψ iy).1 := hinjψ.ne hya'.symm
        have hna_ay' : ¬ G.Adj (ψ ia).1 (ψ iy).1 := fun h ↦ hna_ay (ψ.map_adj_iff.mp h)
        have hby_c4 : (cycleGraph 4).Adj ib iy :=
          (by decide : ∀ ia ib iy : Fin 4, (cycleGraph 4).Adj ia ib → iy ≠ ia → iy ≠ ib →
            ¬ (cycleGraph 4).Adj ia iy → (cycleGraph 4).Adj ib iy) ia ib iy hadj_ab hya' hyb' hna_ay
        have hb_cm : (ψ ib).1 ∈ G.commonNeighbors (ψ ia).1 (ψ iy).1 :=
          ⟨he'_ψ, (ψ.map_adj_iff.mpr hby_c4).symm⟩
        have hw_cm : (ψ iw).1 ∈ G.commonNeighbors (ψ ia).1 (ψ iy).1 :=
          ⟨ψ.map_adj_iff.mpr haw, ψ.map_adj_iff.mpr hyw⟩
        have hw := (hG.uniqueQuadPartner_spec hne_ay hna_ay' hb_cm).2.2
        have hww : (ψ iw).1 = hG.uniqueQuadPartner hne_ay hna_ay' hb_cm :=
          (hw _ hw_cm).resolve_left (hinjψ.ne hiwb)
        have hz_cm : z' ∈ G.commonNeighbors (ψ ia).1 (ψ iy).1 := ⟨hz'a'_ψ.symm, hz'y_ψ.symm⟩
        rcases hw _ hz_cm with h_eq | h_eq
        · exact hz'Q (h_eq ▸ (ψ ib).2)
        · exact hz'Q ((h_eq.trans hww.symm) ▸ (ψ iw).2)
      · have hne_by : (ψ ib).1 ≠ (ψ iy).1 := hinjψ.ne hyb'.symm
        have hna_by' : ¬ G.Adj (ψ ib).1 (ψ iy).1 := fun h ↦ hna_by (ψ.map_adj_iff.mp h)
        have hay_c4 : (cycleGraph 4).Adj ia iy :=
          (by decide : ∀ ia ib iy : Fin 4, (cycleGraph 4).Adj ia ib → iy ≠ ia → iy ≠ ib →
            ¬ (cycleGraph 4).Adj ib iy → (cycleGraph 4).Adj ia iy) ia ib iy hadj_ab hya' hyb' hna_by
        have ha_cm : (ψ ia).1 ∈ G.commonNeighbors (ψ ib).1 (ψ iy).1 :=
          ⟨he'_ψ.symm, (ψ.map_adj_iff.mpr hay_c4).symm⟩
        have hw_cm : (ψ iw).1 ∈ G.commonNeighbors (ψ ib).1 (ψ iy).1 :=
          ⟨ψ.map_adj_iff.mpr hbw, ψ.map_adj_iff.mpr hyw⟩
        have hw := (hG.uniqueQuadPartner_spec hne_by hna_by' ha_cm).2.2
        have hww : (ψ iw).1 = hG.uniqueQuadPartner hne_by hna_by' ha_cm :=
          (hw _ hw_cm).resolve_left (hinjψ.ne hiwa)
        have hz_cm : z' ∈ G.commonNeighbors (ψ ib).1 (ψ iy).1 := ⟨hz'b'_ψ.symm, hz'y_ψ.symm⟩
        rcases hw _ hz_cm with h_eq | h_eq
        · exact hz'Q (h_eq ▸ (ψ ia).2)
        · exact hz'Q ((h_eq.trans hww.symm) ▸ (ψ iw).2)
    have hz'_in_S : z' ∈ S := by rw [← hins']; exact Finset.mem_insert_self z' Q'
    have hfilt_z' : S.filter (G.Adj z') = {a', b'} := by
      ext y
      rw [← hins']
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hz'y⟩
        rcases hy with rfl | hyQ
        · exact absurd hz'y G.irrefl
        · by_cases hya : y = a'
          · exact Or.inl hya
          · by_cases hyb : y = b'
            · exact Or.inr hyb
            · exact absurd hz'y (hz'_not_Q_rest y hyQ hya hyb)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr ha'Q, hz'a'⟩
        · exact ⟨Or.inr hb'Q, hz'b'⟩
    have hz'_eq : z' = z := by
      refine (hapex z' hz'_in_S).mp ⟨?_, a', b', ?_, ?_, he'⟩
      · rw [hfilt_z', Finset.card_pair he'.ne]
      · rw [hfilt_z']; simp
      · rw [hfilt_z']; simp
    have hQ'_eq : Q' = Q := by
      have h1 : S.erase z' = Q' := by rw [← hins', Finset.erase_insert hz'Q]
      have h2 : S.erase z = Q := by rw [← hins, Finset.erase_insert hz_not_Q]
      rw [← h1, hz'_eq, h2]
    have he'_eq : s(a', b') = e := by
      have hmem_S : ∀ y : V, y ∈ S ↔ y = z ∨ y ∈ Q := fun y ↦ by
        rw [← hins, Finset.mem_insert]
      have hfilt_z : S.filter (G.Adj z) = {(φ 1).1, (φ 2).1} := by
        ext y
        simp only [Finset.mem_filter, hmem_S, Q, z, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hy, hzy⟩
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact absurd hzy G.irrefl
          · exact absurd ((hadj_iff 4 0).mp hzy) (by decide)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd ((hadj_iff 4 3).mp hzy) (by decide)
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), (hadj_iff 4 1).mpr (by decide)⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), (hadj_iff 4 2).mpr (by decide)⟩
      rw [hz'_eq, hfilt_z] at hfilt_z'
      have ha'_in : a' ∈ ({(φ 1).1, (φ 2).1} : Finset V) := by rw [hfilt_z']; simp
      have hb'_in : b' ∈ ({(φ 1).1, (φ 2).1} : Finset V) := by rw [hfilt_z']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_in hb'_in
      rcases ha'_in with rfl | rfl <;> rcases hb'_in with rfl | rfl
      · exact absurd rfl he'.ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl he'.ne
    exact ⟨hQ'_eq, he'_eq, hz'_eq⟩

private lemma cycleFour_adj_cases (i j : Fin 4) (hij : (cycleGraph 4).Adj i j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  revert i j hij; decide

private lemma cycleFour_rotate_edge (ia ib : Fin 4) (hiab : (cycleGraph 4).Adj ia ib) :
    ∃ i0 i1 i2 i3 : Fin 4, i1 = ia ∧ i2 = ib ∧
      (cycleGraph 4).Adj i0 i1 ∧ (cycleGraph 4).Adj i1 i2 ∧
      (cycleGraph 4).Adj i2 i3 ∧ (cycleGraph 4).Adj i3 i0 ∧
      ¬ (cycleGraph 4).Adj i0 i2 ∧ ¬ (cycleGraph 4).Adj i1 i3 ∧
      i0 ≠ i2 ∧ i1 ≠ i3 ∧
      ∀ k : Fin 4, k = i0 ∨ k = i1 ∨ k = i2 ∨ k = i3 := by
  fin_cases ia <;> fin_cases ib <;> revert hiab <;> decide

/-- Count of `T₁` subgraphs: `t₁ = 4 * p₄`. -/
theorem IsUniqueTriangleQuad.t1Count_eq [Fintype V]
    {G : SimpleGraph V} (hG : IsUniqueTriangleQuad G) :
    t1Count G = 4 * polyCount G 4 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty V := hV
    rw [t1Count_def, polyCount_def,
      inducedSubgraphCount_eq_zero_of_lt _ _ (by simp),
      inducedSubgraphCount_eq_zero_of_lt _ _ (by simp)]
  let Q4 := ((Finset.univ : Finset V).powersetCard 4).filter
    fun Q : Finset V ↦ Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V))
  let P5_house := ((Finset.univ : Finset V).powersetCard 5).filter
    fun S : Finset V ↦ Nonempty (houseGraph ≃g G.induce (S : Set V))
  let Pairs := Q4.biUnion fun Q ↦
    (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Q).image fun e ↦ (Q, e)
  have hpairs_card : Pairs.card = 4 * polyCount G 4 := by
    have hdQ : (Q4 : Set (Finset V)).PairwiseDisjoint (fun Q ↦
        (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Q).image fun e ↦ (Q, e)) := by
      intro Q₁ _ Q₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_image] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, h12⟩ := hx₂
      exact hne (Prod.mk.inj h12).1.symm
    rw [Finset.card_biUnion hdQ]
    have hcard_Q : ∀ Q ∈ Q4,
        ((G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Q).image fun e ↦ (Q, e)).card = 4 := by
      intro Q hQ
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      simp only [Q4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hQ
      obtain ⟨hQc, ⟨ψ⟩⟩ := hQ
      have hinj : Function.Injective (fun i : Fin 4 ↦ (ψ i).1) :=
        Subtype.val_injective.comp ψ.injective
      have hQ_eq : Q = Finset.univ.image (fun i : Fin 4 ↦ (ψ i).1) := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
        · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (ψ i).2
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hQc]
      have hfilt : (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Q) =
          {s((ψ 0).1, (ψ 1).1), s((ψ 1).1, (ψ 2).1),
           s((ψ 2).1, (ψ 3).1), s((ψ 3).1, (ψ 0).1)} := by
        ext e
        induction e using Sym2.ind with | _ a b =>
        simp only [Finset.mem_filter, G.mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
          Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨hab, ha, hb⟩
          rw [hQ_eq, Finset.mem_image] at ha hb
          obtain ⟨i, _, rfl⟩ := ha
          obtain ⟨j, _, rfl⟩ := hb
          have hij : (cycleGraph 4).Adj i j := ψ.map_adj_iff.mp hab
          rcases cycleFour_adj_cases i j hij with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
              (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
            refine ⟨ψ.map_adj_iff.mpr (by decide), (ψ _).2, (ψ _).2⟩
      rw [hfilt,
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)) <;>
            exact absurd (hinj h) (by decide)),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;>
            exact absurd (hinj h) (by decide)),
        Finset.card_pair (by
          simp only [ne_eq, Sym2.eq_iff]
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
            exact absurd (hinj h) (by decide))]
    rw [Finset.sum_congr rfl hcard_Q, Finset.sum_const, smul_eq_mul, mul_comm,
      polyCount_def, inducedSubgraphCount_def, Fintype.card_fin]
  let apexOf (x : Finset V × Sym2 V) : V :=
    if h : ∃ a b, x.2 = s(a, b) ∧ G.Adj a b then
      hG.uniqueTrianglePartner h.choose_spec.choose_spec.2
    else Classical.arbitrary V
  have hapex_spec : ∀ x ∈ Pairs,
      ∃ (Q : Finset V) (a b : V), x = (Q, s(a, b)) ∧
        Q.card = 4 ∧ Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) ∧
        G.Adj a b ∧ a ∈ Q ∧ b ∈ Q ∧
        G.Adj (apexOf x) a ∧ G.Adj (apexOf x) b ∧ apexOf x ∉ Q := by
    intro ⟨Q₀, e⟩ hx
    simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hx
    obtain ⟨Q, hQ', e', ⟨he'E, he'Q⟩, hQ0, he0⟩ := hx
    subst hQ0; subst he0
    induction e' using Sym2.ind with | _ a b =>
    rw [G.mem_edgeFinset] at he'E
    have hcond : ∃ u v, s(a, b) = s(u, v) ∧ G.Adj u v := ⟨a, b, rfl, he'E⟩
    set u := hcond.choose
    set v := hcond.choose_spec.choose
    have huv_eq : s(a, b) = s(u, v) := hcond.choose_spec.choose_spec.1
    have huv : G.Adj u v := hcond.choose_spec.choose_spec.2
    have hap_def : apexOf (Q, s(a, b)) = hG.uniqueTrianglePartner huv := by
      simp only [apexOf, hcond, ↓reduceDIte]
    have hz_a : G.Adj (apexOf (Q, s(a, b))) a := by
      rw [hap_def]
      rcases Sym2.eq_iff.mp huv_eq with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha]; exact (hG.adj_left_uniqueTrianglePartner huv).symm
      · rw [ha]; exact (hG.adj_right_uniqueTrianglePartner huv).symm
    have hz_b : G.Adj (apexOf (Q, s(a, b))) b := by
      rw [hap_def]
      rcases Sym2.eq_iff.mp huv_eq with ⟨_, hb⟩ | ⟨_, hb⟩
      · rw [hb]; exact (hG.adj_right_uniqueTrianglePartner huv).symm
      · rw [hb]; exact (hG.adj_left_uniqueTrianglePartner huv).symm
    simp only [Q4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hQ'
    have haQ : a ∈ Q := he'Q a (Sym2.mem_mk_left a b)
    have hbQ : b ∈ Q := he'Q b (Sym2.mem_mk_right a b)
    have hz_not_Q : apexOf (Q, s(a, b)) ∉ Q := by
      intro hzQ
      obtain ⟨hQc, ⟨ψ⟩⟩ := hQ'
      have hadj1 : (cycleGraph 4).Adj (ψ.symm ⟨a, haQ⟩) (ψ.symm ⟨b, hbQ⟩) :=
        ψ.map_adj_iff.mp (by simpa using he'E)
      have hadj2 : (cycleGraph 4).Adj (ψ.symm ⟨apexOf (Q, s(a, b)), hzQ⟩) (ψ.symm ⟨a, haQ⟩) :=
        ψ.map_adj_iff.mp (by simpa using hz_a)
      have hadj3 : (cycleGraph 4).Adj (ψ.symm ⟨apexOf (Q, s(a, b)), hzQ⟩) (ψ.symm ⟨b, hbQ⟩) :=
        ψ.map_adj_iff.mp (by simpa using hz_b)
      exact (by decide : ∀ i j k : Fin 4,
        ¬ ((cycleGraph 4).Adj i j ∧ (cycleGraph 4).Adj k i ∧ (cycleGraph 4).Adj k j))
        _ _ _ ⟨hadj1, hadj2, hadj3⟩
    exact ⟨Q, a, b, rfl, hQ'.1, hQ'.2, he'E, haQ, hbQ, hz_a, hz_b, hz_not_Q⟩
  rw [t1Count_def, inducedSubgraphCount_def, Fintype.card_fin]
  change P5_house.card = _
  rw [← hpairs_card]
  have hmem_map : ∀ x ∈ Pairs, insert (apexOf x) x.1 ∈ P5_house := by
    intro x hx
    obtain ⟨Q, a, b, rfl, hQc, ⟨ψ⟩, hab, haQ, hbQ, hza, hzb, hzQ⟩ := hapex_spec x hx
    simp only [P5_house, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨by rw [Finset.card_insert_of_notMem hzQ, hQc], ?_⟩
    have hinj : Function.Injective (fun i : Fin 4 ↦ (ψ i).1) :=
      Subtype.val_injective.comp ψ.injective
    have hQ_eq : Q = Finset.univ.image (fun i : Fin 4 ↦ (ψ i).1) := by
      refine (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
      · rw [Finset.mem_image] at hy; obtain ⟨i, _, rfl⟩ := hy; exact (ψ i).2
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hQc]
    rw [hQ_eq, Finset.mem_image] at haQ hbQ
    obtain ⟨ia, _, rfl⟩ := haQ
    obtain ⟨ib, _, rfl⟩ := hbQ
    have hiab : (cycleGraph 4).Adj ia ib := ψ.map_adj_iff.mp hab
    obtain ⟨i0, i1, i2, i3, rfl, rfl, h01, h12, h23, h30, na02, na13, ne02, ne13, hcov⟩ :=
      cycleFour_rotate_edge ia ib hiab
    have hmem_Q : ∀ y : V,
        y ∈ Q ↔ y ∈ ({(ψ i0).1, (ψ i1).1, (ψ i2).1, (ψ i3).1} : Finset V) := by
      intro y
      have hy_iff : y ∈ Finset.univ.image (fun i : Fin 4 ↦ (ψ i).1) ↔
          y ∈ ({(ψ i0).1, (ψ i1).1, (ψ i2).1, (ψ i3).1} : Finset V) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩
          rcases hcov k with rfl | rfl | rfl | rfl <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
      calc y ∈ Q ↔ y ∈ Finset.univ.image (fun i : Fin 4 ↦ (ψ i).1) := by
            exact congrArg (y ∈ ·) hQ_eq |>.to_iff
        _ ↔ y ∈ ({(ψ i0).1, (ψ i1).1, (ψ i2).1, (ψ i3).1} : Finset V) := hy_iff
    have hna_z0 : ¬ G.Adj (apexOf (Q, s((ψ i1).1, (ψ i2).1))) (ψ i0).1 := by
      intro hz0
      have hne02' : (ψ i0).1 ≠ (ψ i2).1 := hinj.ne ne02
      have hna02' : ¬ G.Adj (ψ i0).1 (ψ i2).1 := fun h ↦ na02 (ψ.map_adj_iff.mp h)
      have h1_cm : (ψ i1).1 ∈ G.commonNeighbors (ψ i0).1 (ψ i2).1 :=
        ⟨ψ.map_adj_iff.mpr h01, (ψ.map_adj_iff.mpr h12).symm⟩
      have h3_cm : (ψ i3).1 ∈ G.commonNeighbors (ψ i0).1 (ψ i2).1 :=
        ⟨(ψ.map_adj_iff.mpr h30).symm, ψ.map_adj_iff.mpr h23⟩
      have hw := (hG.uniqueQuadPartner_spec hne02' hna02' h1_cm).2.2
      have hw3 : (ψ i3).1 = hG.uniqueQuadPartner hne02' hna02' h1_cm :=
        (hw _ h3_cm).resolve_left (hinj.ne ne13.symm)
      have hz_cm : apexOf (Q, s((ψ i1).1, (ψ i2).1)) ∈ G.commonNeighbors (ψ i0).1 (ψ i2).1 :=
        ⟨hz0.symm, hzb.symm⟩
      rcases hw _ hz_cm with h_eq | h_eq
      · exact hzQ ((hmem_Q _).mpr (by rw [h_eq]; simp))
      · exact hzQ ((hmem_Q _).mpr (by rw [h_eq, ← hw3]; simp))
    have hna_z3 : ¬ G.Adj (apexOf (Q, s((ψ i1).1, (ψ i2).1))) (ψ i3).1 := by
      intro hz3
      have hne13' : (ψ i1).1 ≠ (ψ i3).1 := hinj.ne ne13
      have hna13' : ¬ G.Adj (ψ i1).1 (ψ i3).1 := fun h ↦ na13 (ψ.map_adj_iff.mp h)
      have h2_cm : (ψ i2).1 ∈ G.commonNeighbors (ψ i1).1 (ψ i3).1 :=
        ⟨ψ.map_adj_iff.mpr h12, (ψ.map_adj_iff.mpr h23).symm⟩
      have h0_cm : (ψ i0).1 ∈ G.commonNeighbors (ψ i1).1 (ψ i3).1 :=
        ⟨(ψ.map_adj_iff.mpr h01).symm, ψ.map_adj_iff.mpr h30⟩
      have hw := (hG.uniqueQuadPartner_spec hne13' hna13' h2_cm).2.2
      have hw0 : (ψ i0).1 = hG.uniqueQuadPartner hne13' hna13' h2_cm :=
        (hw _ h0_cm).resolve_left (hinj.ne ne02)
      have hz_cm : apexOf (Q, s((ψ i1).1, (ψ i2).1)) ∈ G.commonNeighbors (ψ i1).1 (ψ i3).1 :=
        ⟨hza.symm, hz3.symm⟩
      rcases hw _ hz_cm with h_eq | h_eq
      · exact hzQ ((hmem_Q _).mpr (by rw [h_eq]; simp))
      · exact hzQ ((hmem_Q _).mpr (by rw [h_eq, ← hw0]; simp))
    have hS_list : insert (apexOf (Q, s((ψ i1).1, (ψ i2).1))) Q =
        {(ψ i0).1, (ψ i1).1, (ψ i2).1, (ψ i3).1,
         apexOf (Q, s((ψ i1).1, (ψ i2).1))} := by
      refine Finset.ext fun y ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, hmem_Q]
      tauto
    rw [hS_list]
    exact ⟨houseGraphIsoInduce (ψ.map_adj_iff.mpr h01) (ψ.map_adj_iff.mpr h12)
      (ψ.map_adj_iff.mpr h23) (ψ.map_adj_iff.mpr h30) hza hzb
      (fun h ↦ na02 (ψ.map_adj_iff.mp h)) (fun h ↦ na13 (ψ.map_adj_iff.mp h))
      hna_z0 hna_z3 (hinj.ne ne02) (hinj.ne ne13)
      (fun h ↦ hzQ ((hmem_Q _).mpr (by rw [h]; simp)))
      (fun h ↦ hzQ ((hmem_Q _).mpr (by rw [h]; simp)))⟩
  refine (Finset.card_bij
    (fun (x : Finset V × Sym2 V) _ ↦ insert (apexOf x) x.1) hmem_map ?_ ?_).symm
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hS_mem := hmem_map x₁ hx₁
    simp only [P5_house, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hS_mem
    obtain ⟨hcardS, ⟨φ⟩⟩ := hS_mem
    have hd := (houseGraph_unique_decomp hG hcardS φ).2.2.2.2.2.2
    obtain ⟨Q₁, a₁, b₁, rfl, hQ₁c, hψ₁, hab₁, ha₁Q, hb₁Q, hza₁, hzb₁, hz₁Q⟩ := hapex_spec x₁ hx₁
    obtain ⟨Q₂, a₂, b₂, rfl, hQ₂c, hψ₂, hab₂, ha₂Q, hb₂Q, hza₂, hzb₂, hz₂Q⟩ := hapex_spec x₂ hx₂
    have h1 := hd Q₁ s(a₁, b₁) (apexOf (Q₁, s(a₁, b₁))) hQ₁c hψ₁
      ((mem_edgeFinset).mpr hab₁) (fun y hy ↦ by
        simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption)
      hz₁Q (fun y hy ↦ by
        simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption) rfl
    have h2 := hd Q₂ s(a₂, b₂) (apexOf (Q₂, s(a₂, b₂))) hQ₂c hψ₂
      ((mem_edgeFinset).mpr hab₂) (fun y hy ↦ by
        simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption)
      hz₂Q (fun y hy ↦ by
        simp only [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption) hEq.symm
    exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm)
  · intro S hS
    simp only [P5_house, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hS
    obtain ⟨hcardS, ⟨φ⟩⟩ := hS
    obtain ⟨hQc, hψ, heE, heQ, hzQ, hins, _⟩ := houseGraph_unique_decomp hG hcardS φ
    let Q₀ : Finset V := {(φ 0).1, (φ 1).1, (φ 2).1, (φ 3).1}
    let e₀ : Sym2 V := s((φ 1).1, (φ 2).1)
    have hx_mem : (Q₀, e₀) ∈ Pairs := by
      simp only [Pairs, Q4, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Prod.mk.injEq]
      exact ⟨Q₀, ⟨hQc, hψ⟩, e₀, ⟨heE, heQ⟩, rfl, rfl⟩
    refine ⟨(Q₀, e₀), hx_mem, ?_⟩
    have hadj12 : G.Adj (φ 1).1 (φ 2).1 := φ.map_adj_iff.mpr (by decide : houseGraph.Adj 1 2)
    have hadj41 : G.Adj (φ 4).1 (φ 1).1 := φ.map_adj_iff.mpr (by decide : houseGraph.Adj 4 1)
    have hadj42 : G.Adj (φ 4).1 (φ 2).1 := φ.map_adj_iff.mpr (by decide : houseGraph.Adj 4 2)
    have hcond : ∃ u v, e₀ = s(u, v) ∧ G.Adj u v := ⟨(φ 1).1, (φ 2).1, rfl, hadj12⟩
    set u := hcond.choose
    set v := hcond.choose_spec.choose
    have huv_eq : e₀ = s(u, v) := hcond.choose_spec.choose_spec.1
    have huv : G.Adj u v := hcond.choose_spec.choose_spec.2
    have hap_eq : apexOf (Q₀, e₀) = (φ 4).1 := by
      have hap_def : apexOf (Q₀, e₀) = hG.uniqueTrianglePartner huv := by
        simp only [apexOf, hcond, ↓reduceDIte]
      rw [hap_def]
      rcases Sym2.eq_iff.mp huv_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact (hG.uniqueTrianglePartner_eq huv (hu ▸ hadj41.symm) (hv ▸ hadj42.symm)).symm
      · exact (hG.uniqueTrianglePartner_eq huv (hv ▸ hadj42.symm) (hu ▸ hadj41.symm)).symm
    rw [hap_eq]
    exact hins

end WalkClassification

end Papers.arxiv_2409_10620
