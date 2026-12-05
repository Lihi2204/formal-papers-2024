module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11874.Preliminaries

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Dimensional Exact Cluster Counts and Average Cluster Sizes (§5.1 of `arXiv:2410.11874`)

This module proves the results of Section 5.1 of `arXiv:2410.11874` under standard Lean axioms:
exact Moore grid edge and triangle counts, base cases and closed forms for `c(n, 1)`, `c(n, 2)`,
and `c(n, 3)` (`main.tex:2692–2715`), and the exact subquadratic limit `lim_{n → ∞} c(n, k_n) = 1`
whenever `1 ≤ k_n` and `k_n = o(n^2)` (`main.tex:3337–3405`).
-/

public section

namespace Papers.arxiv_2410_11874

open Asymptotics Filter Finset PaperLib Topology

/-! ### §5.1 Exact 2D Moore Edge/Triangle Counts, `c(n, 2)`, `c(n, 3)`, and Subquadratic Limit -/

/-- Exact number of unordered edges in `mooreGridGraph n n`:
`2 * (n - 1)^2 + 2 * n * (n - 1)` (`main.tex:2693`). -/
theorem card_mooreGridGraph_edgePairs (n : ℕ) :
    ((statesOfCard n n 2).filter fun S ↦
      ∃ u ∈ S, ∃ v ∈ S, (mooreGridGraph n n).Adj u v).card =
      2 * (n - 1) * (n - 1) + 2 * n * (n - 1) := by
  classical
  -- Count ordered adjacent pairs: `∑ u, deg(u) = 2 * card(edges)`
  let E2 := (statesOfCard n n 2).filter fun S ↦
    ∃ u ∈ S, ∃ v ∈ S, (mooreGridGraph n n).Adj u v
  let ordAdj := (univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun p ↦
    (mooreGridGraph n n).Adj p.1 p.2
  have hdouble : ordAdj.card = 2 * E2.card := by
    let dirSet := ordAdj.filter fun p ↦
      (p.1.1 : ℕ) < (p.2.1 : ℕ) ∨ ((p.1.1 : ℕ) = (p.2.1 : ℕ) ∧ (p.1.2 : ℕ) < (p.2.2 : ℕ))
    have hbij : dirSet.card = E2.card := by
      refine card_bij (fun p _ ↦ {p.1, p.2}) (fun p hp ↦ ?_) (fun p₁ h₁ p₂ h₂ heq ↦ ?_)
        fun S hS ↦ ?_
      · rcases mem_filter.mp hp with ⟨hadj, _⟩
        have hne : p.1 ≠ p.2 := (mem_filter.mp hadj).2.1
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, card_pair hne⟩,
          p.1, by simp, p.2, by simp, (mem_filter.mp hadj).2⟩
      · have ho1 := (mem_filter.mp h₁).2
        have ho2 := (mem_filter.mp h₂).2
        have h1in : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ by simp
        have h2in : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at h1in h2in
        rcases h1in with h11 | h12 <;> rcases h2in with h21 | h22
        · exfalso; rw [h11, h21] at ho1; omega
        · exact Prod.ext h11 h22
        · exfalso; rw [h12, h21] at ho1; omega
        · exfalso; rw [h12, h22] at ho1; omega
      · rcases mem_filter.mp hS with ⟨_, u, hu, v, hv, huv⟩
        have hpair : S = {u, v} :=
          (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩)
            (by rw [(mem_filter.mp (mem_filter.mp hS).1).2, card_pair huv.1])).symm
        by_cases hlt : (u.1 : ℕ) < (v.1 : ℕ) ∨ ((u.1 : ℕ) = (v.1 : ℕ) ∧ (u.2 : ℕ) < (v.2 : ℕ))
        · exact ⟨(u, v), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv⟩, hlt⟩, hpair.symm⟩
        · have hrev : (v.1 : ℕ) < (u.1 : ℕ) ∨ ((v.1 : ℕ) = (u.1 : ℕ) ∧ (v.2 : ℕ) < (u.2 : ℕ)) := by
            have hne : (u.1 : ℕ) ≠ (v.1 : ℕ) ∨ (u.2 : ℕ) ≠ (v.2 : ℕ) := by
              by_contra hc; push Not at hc
              exact huv.1 (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
            omega
          exact ⟨(v, u), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv.symm⟩, hrev⟩,
            by rw [pair_comm, hpair]⟩
    -- Partition `ordAdj` into `dirSet` and its swap
    have hcomp : (ordAdj.filter fun p ↦
        ¬ ((p.1.1 : ℕ) < (p.2.1 : ℕ) ∨ ((p.1.1 : ℕ) = (p.2.1 : ℕ) ∧
          (p.1.2 : ℕ) < (p.2.2 : ℕ)))).card =
        dirSet.card := by
      refine card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        fun q hq ↦ ⟨(q.2, q.1), ?_, by simp⟩
      · rcases mem_filter.mp hp with ⟨hadj, hnot⟩
        have huv := (mem_filter.mp hadj).2
        have hne : (p.1.1 : ℕ) ≠ (p.2.1 : ℕ) ∨ (p.1.2 : ℕ) ≠ (p.2.2 : ℕ) := by
          by_contra hc; push Not at hc
          exact huv.1 (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv.symm⟩, by dsimp; omega⟩
      · rcases mem_filter.mp hq with ⟨hadj, hlt⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hadj).2.symm⟩,
          by dsimp at hlt ⊢; omega⟩
    have hpart := card_filter_add_card_filter_not (s := ordAdj) fun p ↦
      (p.1.1 : ℕ) < (p.2.1 : ℕ) ∨ ((p.1.1 : ℕ) = (p.2.1 : ℕ) ∧ (p.1.2 : ℕ) < (p.2.2 : ℕ))
    change dirSet.card + _ = ordAdj.card at hpart
    rw [hcomp, hbij] at hpart
    omega
  -- Also partition `dirSet`-equivalent edges into horizontal, vertical, diag, and anti-diag
  have hcount : ordAdj.card = 2 * (2 * (n - 1) * (n - 1) + 2 * n * (n - 1)) := by
    rcases n with _ | m
    · simp [ordAdj]
    · -- In `(m + 1) × (m + 1)`: `|i - i'| ≤ 1` pairs count = `m + 1 + 2 * m = 3 * m + 1`,
      -- so `|(i,j) - (i',j')|_∞ ≤ 1` pairs = `(3 m + 1)^2`, minus diagonal `(m + 1)^2` =
      -- `8 m^2 + 4 m = 2 * (2 m^2 + 2 (m + 1) m)`!
      let close1D := (univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
        |(p.1 : ℤ) - (p.2 : ℤ)| ≤ 1
      have hc1 : close1D.card = 3 * m + 1 := by
        let diag := (univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦ p.1 = p.2
        let up := (univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
          (p.2 : ℕ) = (p.1 : ℕ) + 1
        let dn := (univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
          (p.1 : ℕ) = (p.2 : ℕ) + 1
        have hunion : close1D = diag ∪ (up ∪ dn) := by
          ext p; simp only [close1D, diag, up, dn, mem_filter, mem_univ, true_and, mem_union,
            Fin.ext_iff, abs_le]; omega
        have hd1 : Disjoint diag (up ∪ dn) := by
          rw [disjoint_left]; intro p h1 h2
          simp only [diag, up, dn, mem_filter, mem_union, Fin.ext_iff] at h1 h2; omega
        have hd2 : Disjoint up dn := by
          rw [disjoint_left]; intro p h1 h2
          simp only [up, dn, mem_filter] at h1 h2; omega
        have hcd : diag.card = m + 1 := by
          refine card_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _)
            (fun p₁ h₁ p₂ h₂ h ↦ Prod.ext h (by rw [← (mem_filter.mp h₁).2, ← (mem_filter.mp h₂).2,
              h]))
            (fun i _ ↦ ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩) |>.trans (card_fin _)
        have hcu : up.card = m := by
          refine (card_bij (fun p hp ↦ (⟨(p.1 : ℕ), by
              have h1 := (mem_filter.mp hp).2; have h2 := p.2.2; omega⟩ : Fin m))
            (fun _ _ ↦ mem_univ _)
            (fun p₁ h₁ p₂ h₂ h ↦ by
              have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := by simpa using congrArg Fin.val h
              exact Prod.ext (Fin.ext h1) (Fin.ext (by
                rw [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2, h1])))
            fun i _ ↦ ⟨(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩),
              mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩).trans (card_fin m)
        have hcdn : dn.card = m := by
          refine (card_bij (fun p hp ↦ (⟨(p.2 : ℕ), by
              have h1 := (mem_filter.mp hp).2; have h2 := p.1.2; omega⟩ : Fin m))
            (fun _ _ ↦ mem_univ _)
            (fun p₁ h₁ p₂ h₂ h ↦ by
              have h2 : (p₁.2 : ℕ) = (p₂.2 : ℕ) := by simpa using congrArg Fin.val h
              exact Prod.ext (Fin.ext (by
                rw [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2, h2])) (Fin.ext h2))
            fun i _ ↦ ⟨(⟨i.1 + 1, by omega⟩, ⟨i.1, by omega⟩),
              mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩).trans (card_fin m)
        rw [hunion, card_union_of_disjoint hd1, card_union_of_disjoint hd2, hcd, hcu, hcdn]
        omega
      let close2D := (univ : Finset ((Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m +
        1)))).filter
        fun p ↦ |(p.1.1 : ℤ) - (p.2.1 : ℤ)| ≤ 1 ∧ |(p.1.2 : ℤ) - (p.2.2 : ℤ)| ≤ 1
      have hc2 : close2D.card = (3 * m + 1) * (3 * m + 1) := by
        rw [← hc1, ← card_product]
        refine card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
          (fun p hp ↦ mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.2⟩⟩)
          (fun p₁ _ p₂ _ h ↦ by
            rcases Prod.mk.inj h with ⟨ha, hb⟩
            rcases Prod.mk.inj ha with ⟨h11, h21⟩
            rcases Prod.mk.inj hb with ⟨h12, h22⟩
            exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22))
          fun q hq ↦ ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)),
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_product.mp hq).1).2,
              (mem_filter.mp (mem_product.mp hq).2).2⟩, rfl⟩
      let diag2D := (univ : Finset ((Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m +
        1)))).filter
        fun p ↦ p.1 = p.2
      have hcd2 : diag2D.card = (m + 1) * (m + 1) := by
        refine card_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _)
          (fun p₁ h₁ p₂ h₂ h ↦ Prod.ext h (by rw [← (mem_filter.mp h₁).2, ← (mem_filter.mp h₂).2,
            h]))
          (fun u _ ↦ ⟨(u, u), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩) |>.trans (by simp)
      have hsplit : close2D = ordAdj ∪ diag2D := by
        ext p
        rw [mem_union]
        have hp1 : p ∈ close2D ↔
            |(p.1.1 : ℤ) - (p.2.1 : ℤ)| ≤ 1 ∧ |(p.1.2 : ℤ) - (p.2.2 : ℤ)| ≤ 1 :=
          mem_filter.trans (and_iff_right (mem_univ p))
        have hp2 : p ∈ ordAdj ↔ p.1 ≠ p.2 ∧
            |(p.1.1 : ℤ) - (p.2.1 : ℤ)| ≤ 1 ∧ |(p.1.2 : ℤ) - (p.2.2 : ℤ)| ≤ 1 :=
          mem_filter.trans (and_iff_right (mem_univ p))
        have hp3 : p ∈ diag2D ↔ p.1 = p.2 :=
          mem_filter.trans (and_iff_right (mem_univ p))
        rw [hp1, hp2, hp3]
        by_cases h : p.1 = p.2
        · refine ⟨fun _ ↦ Or.inr h, fun _ ↦ ?_⟩
          rw [h]; simp
        · simp [h]
      have hdisj : Disjoint ordAdj diag2D := by
        rw [disjoint_left]; intro p h1 h2
        exact (mem_filter.mp h1).2.1 (mem_filter.mp h2).2
      rw [hsplit, card_union_of_disjoint hdisj, hcd2] at hc2
      simp only [add_tsub_cancel_right]
      have : ordAdj.card + (m + 1) * (m + 1) = (3 * m + 1) * (3 * m + 1) := hc2
      have hpoly : (3 * m + 1) * (3 * m + 1) =
          2 * (2 * m * m + 2 * (m + 1) * m) + (m + 1) * (m + 1) := by ring
      omega
  rw [hcount] at hdouble
  exact _root_.Nat.eq_of_mul_eq_mul_left (by omega) hdouble.symm

/-- Exact number of triangles (3-cliques) in `mooreGridGraph n n`: `4 * (n - 1)^2`. -/
private lemma card_mooreGridGraph_triangles {n : ℕ} (hn : 2 ≤ n) :
    ((statesOfCard n n 3).filter fun S ↦
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (mooreGridGraph n n).Adj u v).card =
      4 * (n - 1) * (n - 1) := by
  classical
  -- Biject triangles with `(i, j, c) ∈ Fin (n - 1) × Fin (n - 1) × Fin 4` (2×2 square minus 1
  -- corner)
  let mkCorner (i j : Fin (n - 1)) : Fin 4 → Fin n × Fin n
    | 0 => (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)
    | 1 => (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩)
    | 2 => (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩)
    | 3 => (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)
  have hcorner_inj : ∀ i j, Function.Injective (mkCorner i j) := by
    intro i j a b h
    fin_cases a <;> fin_cases b <;> simp [mkCorner, Fin.ext_iff] at h ⊢
  let sqSet (i j : Fin (n - 1)) : Finset (Fin n × Fin n) := univ.image (mkCorner i j)
  let mkTri (t : Fin (n - 1) × Fin (n - 1) × Fin 4) : Finset (Fin n × Fin n) :=
    (sqSet t.1 t.2.1).erase (mkCorner t.1 t.2.1 t.2.2)
  have hmem_sq : ∀ (i j : Fin (n - 1)) (u : Fin n × Fin n),
      u ∈ sqSet i j ↔ ((u.1 : ℕ) = i.1 ∨ (u.1 : ℕ) = i.1 + 1) ∧
        ((u.2 : ℕ) = j.1 ∨ (u.2 : ℕ) = j.1 + 1) := by
    intro i j u
    simp only [sqSet, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩; fin_cases c <;> simp [mkCorner]
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact ⟨0, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩
      · exact ⟨1, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩
      · exact ⟨2, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩
      · exact ⟨3, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩
  have hsq_card : ∀ i j, (sqSet i j).card = 4 := fun i j ↦ by
    rw [card_image_of_injective _ (hcorner_inj i j), card_fin]
  have hbij : (univ : Finset (Fin (n - 1) × Fin (n - 1) × Fin 4)).card =
      ((statesOfCard n n 3).filter fun S ↦
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (mooreGridGraph n n).Adj u v).card := by
    refine card_bij (fun t _ ↦ mkTri t) (fun t _ ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_) fun S hS ↦ ?_
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, fun u hu v hv huv ↦ ?_⟩
      · rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)), hsq_card]
      · have hu' := (hmem_sq t.1 t.2.1 u).mp (mem_of_mem_erase hu)
        have hv' := (hmem_sq t.1 t.2.1 v).mp (mem_of_mem_erase hv)
        exact ⟨huv, by rw [abs_le]; omega, by rw [abs_le]; omega⟩
    · -- A 3-element subset of `sqSet i j` hits both rows `i, i + 1` and both cols `j, j + 1`!
      have hmem_tri : ∀ i j (a b : Fin 4), a ≠ b → mkCorner i j a ∈ mkTri (i, j, b) :=
        fun i j a b h ↦ mem_erase.mpr ⟨fun he ↦ h (hcorner_inj i j he),
          mem_image_of_mem _ (mem_univ _)⟩
      have hboth_rows : ∀ (t : Fin (n - 1) × Fin (n - 1) × Fin 4) (r : ℕ),
          r = t.1.1 ∨ r = t.1.1 + 1 → ∃ u ∈ mkTri t, (u.1 : ℕ) = r := by
        rintro ⟨i, j, c⟩ r hr
        fin_cases c <;> rcases hr with rfl | rfl
        · exact ⟨mkCorner i j 1, hmem_tri i j 1 0 (by decide), rfl⟩
        · exact ⟨mkCorner i j 2, hmem_tri i j 2 0 (by decide), rfl⟩
        · exact ⟨mkCorner i j 0, hmem_tri i j 0 1 (by decide), rfl⟩
        · exact ⟨mkCorner i j 2, hmem_tri i j 2 1 (by decide), rfl⟩
        · exact ⟨mkCorner i j 0, hmem_tri i j 0 2 (by decide), rfl⟩
        · exact ⟨mkCorner i j 3, hmem_tri i j 3 2 (by decide), rfl⟩
        · exact ⟨mkCorner i j 0, hmem_tri i j 0 3 (by decide), rfl⟩
        · exact ⟨mkCorner i j 2, hmem_tri i j 2 3 (by decide), rfl⟩
      have hboth_cols : ∀ (t : Fin (n - 1) × Fin (n - 1) × Fin 4) (k : ℕ),
          k = t.2.1.1 ∨ k = t.2.1.1 + 1 → ∃ u ∈ mkTri t, (u.2 : ℕ) = k := by
        rintro ⟨i, j, c⟩ k hk
        fin_cases c <;> rcases hk with rfl | rfl
        · exact ⟨mkCorner i j 2, hmem_tri i j 2 0 (by decide), rfl⟩
        · exact ⟨mkCorner i j 1, hmem_tri i j 1 0 (by decide), rfl⟩
        · exact ⟨mkCorner i j 0, hmem_tri i j 0 1 (by decide), rfl⟩
        · exact ⟨mkCorner i j 3, hmem_tri i j 3 1 (by decide), rfl⟩
        · exact ⟨mkCorner i j 0, hmem_tri i j 0 2 (by decide), rfl⟩
        · exact ⟨mkCorner i j 1, hmem_tri i j 1 2 (by decide), rfl⟩
        · exact ⟨mkCorner i j 0, hmem_tri i j 0 3 (by decide), rfl⟩
        · exact ⟨mkCorner i j 1, hmem_tri i j 1 3 (by decide), rfl⟩
      rcases hboth_rows t₁ t₁.1.1 (Or.inl rfl) with ⟨u0, hu0, hu0r⟩
      rcases hboth_rows t₁ (t₁.1.1 + 1) (Or.inr rfl) with ⟨u1, hu1, hu1r⟩
      have h0in := ((hmem_sq t₂.1 t₂.2.1 u0).mp (mem_of_mem_erase (heq ▸ hu0))).1
      have h1in := ((hmem_sq t₂.1 t₂.2.1 u1).mp (mem_of_mem_erase (heq ▸ hu1))).1
      have hi : t₁.1 = t₂.1 := Fin.ext (by omega)
      rcases hboth_cols t₁ t₁.2.1.1 (Or.inl rfl) with ⟨v0, hv0, hv0c⟩
      rcases hboth_cols t₁ (t₁.2.1.1 + 1) (Or.inr rfl) with ⟨v1, hv1, hv1c⟩
      have hv0in := ((hmem_sq t₂.1 t₂.2.1 v0).mp (mem_of_mem_erase (heq ▸ hv0))).2
      have hv1in := ((hmem_sq t₂.1 t₂.2.1 v1).mp (mem_of_mem_erase (heq ▸ hv1))).2
      have hj : t₁.2.1 = t₂.2.1 := Fin.ext (by omega)
      rcases t₁ with ⟨i₁, j₁, c₁⟩; rcases t₂ with ⟨i₂, j₂, c₂⟩
      dsimp at hi hj; subst hi; subst hj
      have hc : c₁ = c₂ := by
        by_contra hne
        have hmem : mkCorner i₁ j₁ c₁ ∈ mkTri (i₁, j₁, c₂) :=
          mem_erase.mpr ⟨fun h ↦ hne (hcorner_inj i₁ j₁ h), mem_image_of_mem _ (mem_univ _)⟩
        rw [← heq] at hmem
        exact notMem_erase _ _ hmem
      rw [hc]
    · rcases mem_filter.mp hS with ⟨hSc, hclq⟩
      have hcard3 : S.card = 3 := (mem_filter.mp hSc).2
      have hne : S.Nonempty := card_pos.mp (by omega)
      let i0 : ℕ := min (n - 2) ((S.image fun u ↦ (u.1 : ℕ)).min' (hne.image _))
      let j0 : ℕ := min (n - 2) ((S.image fun u ↦ (u.2 : ℕ)).min' (hne.image _))
      let fi : Fin (n - 1) := ⟨i0, by omega⟩
      let fj : Fin (n - 1) := ⟨j0, by omega⟩
      have hsub : S ⊆ sqSet fi fj := by
        intro u hu
        rw [hmem_sq]
        have hr_min_mem := min'_mem (S.image fun x ↦ (x.1 : ℕ)) (hne.image _)
        rcases mem_image.mp hr_min_mem with ⟨v, hv, hvr⟩
        have hr_ge : (v.1 : ℕ) ≤ (u.1 : ℕ) := hvr ▸ min'_le _ _ (mem_image_of_mem _ hu)
        have hr_le : (u.1 : ℕ) ≤ (v.1 : ℕ) + 1 := by
          by_cases huv : u = v
          · subst huv; omega
          · have := (hclq u hu v hv huv).2.1; rw [abs_le] at this; omega
        have hc_min_mem := min'_mem (S.image fun x ↦ (x.2 : ℕ)) (hne.image _)
        rcases mem_image.mp hc_min_mem with ⟨w, hw, hwc⟩
        have hc_ge : (w.2 : ℕ) ≤ (u.2 : ℕ) := hwc ▸ min'_le _ _ (mem_image_of_mem _ hu)
        have hc_le : (u.2 : ℕ) ≤ (w.2 : ℕ) + 1 := by
          by_cases huw : u = w
          · subst huw; omega
          · have := (hclq u hu w hw huw).2.2; rw [abs_le] at this; omega
        have hu1 := u.1.2; have hu2 := u.2.2
        have hi0_eq : fi.1 = min (n - 2) (v.1 : ℕ) := by dsimp [fi, i0]; rw [hvr]
        have hj0_eq : fj.1 = min (n - 2) (w.2 : ℕ) := by dsimp [fj, j0]; rw [hwc]
        omega
      have hdiff_card : (sqSet fi fj \ S).card = 1 := by
        rw [card_sdiff_of_subset hsub, hsq_card, hcard3]
      obtain ⟨x, hx⟩ := card_eq_one.mp hdiff_card
      have hx_in : x ∈ sqSet fi fj := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
      obtain ⟨c, _, rfl⟩ := mem_image.mp hx_in
      refine ⟨(fi, fj, c), mem_univ _, ?_⟩
      ext u; simp only [mkTri, mem_erase]
      constructor
      · rintro ⟨hne_x, husq⟩
        by_contra hnotS
        have : u ∈ ({mkCorner fi fj c} : Finset _) := hx ▸ mem_sdiff.mpr ⟨husq, hnotS⟩
        exact hne_x (mem_singleton.mp this)
      · intro huS
        refine ⟨fun heq ↦ ?_, hsub huS⟩
        have : u ∈ sqSet fi fj \ S := hx ▸ mem_singleton.mpr heq
        exact (mem_sdiff.mp this).2 huS
  rw [← hbij, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

/-- Forest lower bound on components: adding an edge to a finite graph decreases
  `ConnectedComponent`
count by at most `1`, so `clusterCount n m S + e(S) ≥ S.card`. -/
private lemma card_le_clusterCount_add_edges {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    S.card ≤ clusterCount n m S +
      ((S.powersetCard 2).filter fun P ↦
        ∃ u ∈ P, ∃ v ∈ P, (mooreGridGraph n m).Adj u v).card := by
  classical
  induction S using Finset.induction with
  | empty => simp [clusterCount_eq_card]
  | @insert a T ha ih =>
    let edgeCnt (A : Finset (Fin n × Fin m)) : ℕ :=
      ((A.powersetCard 2).filter fun P ↦
        ∃ u ∈ P, ∃ v ∈ P, (mooreGridGraph n m).Adj u v).card
    change (insert a T).card ≤ clusterCount n m (insert a T) + edgeCnt (insert a T)
    rw [card_insert_of_notMem ha]
    let GA := (mooreGridGraph n m).induce ((insert a T : Finset _) : Set _)
    let GT := (mooreGridGraph n m).induce (T : Set _)
    let mapC : GT.ConnectedComponent → GA.ConnectedComponent :=
      Quot.lift (fun u ↦ GA.connectedComponentMk ⟨u.1, mem_insert_of_mem u.2⟩) fun u v hr ↦
        SimpleGraph.ConnectedComponent.sound (by
          obtain ⟨w⟩ := hr
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy _ ihw =>
            have hedge : GA.Adj ⟨x.1, mem_insert_of_mem x.2⟩ ⟨y.1, mem_insert_of_mem y.2⟩ := hxy
            exact hedge.reachable.trans ihw)
    let ca : GA.ConnectedComponent := GA.connectedComponentMk ⟨a, mem_insert_self a T⟩
    -- Every component of `GA` other than `ca` is in the range of `mapC`
    have hsurj_other : ∀ c : GA.ConnectedComponent, c ≠ ca → ∃ d, mapC d = c := by
      intro c hne
      induction c using SimpleGraph.ConnectedComponent.ind with | h u =>
      rcases mem_insert.mp u.2 with heq | huT
      · exfalso; apply hne
        exact congrArg GA.connectedComponentMk (Subtype.ext heq)
      · exact ⟨GT.connectedComponentMk ⟨u.1, huT⟩, rfl⟩
    -- Any component `d` of `GT` with `mapC d = ca` contains a vertex `u ∈ T` adjacent to `a`!
    let nbT := T.filter fun u ↦ (mooreGridGraph n m).Adj a u
    have hedge_add : edgeCnt T + nbT.card = edgeCnt (insert a T) := by
      let oldE := (T.powersetCard 2).filter fun P ↦
        ∃ u ∈ P, ∃ v ∈ P, (mooreGridGraph n m).Adj u v
      let newE := ((insert a T).powersetCard 2).filter fun P ↦
        a ∈ P ∧ ∃ u ∈ P, ∃ v ∈ P, (mooreGridGraph n m).Adj u v
      have hunion : ((insert a T).powersetCard 2).filter
          (fun P ↦ ∃ u ∈ P, ∃ v ∈ P, (mooreGridGraph n m).Adj u v) = oldE ∪ newE := by
        ext P
        simp only [oldE, newE, mem_filter, mem_union, mem_powersetCard, subset_insert_iff]
        by_cases haP : a ∈ P
        · simp only [haP, true_and]
          constructor
          · rintro ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩
          · rintro (⟨⟨hsub, _⟩, _⟩ | h)
            · exact absurd (hsub haP) ha
            · exact h
        · simp [haP]
      have hdisj : Disjoint oldE newE := by
        rw [disjoint_left]; intro P h1 h2
        exact ha ((mem_powersetCard.mp (mem_filter.mp h1).1).1 (mem_filter.mp h2).2.1)
      have hnew_card : newE.card = nbT.card := by
        refine (card_bij (fun u _ ↦ {a, u}) (fun u hu ↦ ?_) (fun u₁ h₁ u₂ h₂ h ↦ ?_)
          fun P hP ↦ ?_).symm
        · rcases mem_filter.mp hu with ⟨huT, hau⟩
          refine mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨mem_insert_self a T, singleton_subset_iff.mpr
              (mem_insert_of_mem huT)⟩, card_pair hau.1⟩,
            by simp, a, by simp, u, by simp, hau⟩
        · have : u₁ ∈ ({a, u₂} : Finset _) := h ▸ by simp
          rcases mem_insert.mp this with rfl | h'
          · exact absurd (mem_filter.mp h₁).1 ha
          · exact mem_singleton.mp h'
        · rcases mem_filter.mp hP with ⟨hPc, haP, u, hu, v, hv, huv⟩
          rcases mem_powersetCard.mp hPc with ⟨hPsub, hP2⟩
          have hc1 : (P.erase a).card = 1 := by rw [card_erase_of_mem haP, hP2]
          obtain ⟨w, hw⟩ := card_eq_one.mp hc1
          have hPeq : P = {a, w} := by rw [← insert_erase haP, hw]
          have hwT : w ∈ T := by
            have hwa : w ≠ a := (mem_erase.mp (hw ▸ mem_singleton_self w)).1
            rcases mem_insert.mp (hPsub (mem_of_mem_erase (hw ▸ mem_singleton_self w))) with rfl | h
            · exact absurd rfl hwa
            · exact h
          have haw : (mooreGridGraph n m).Adj a w := by
            rw [hPeq] at hu hv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv.1
            · exact huv
            · exact huv.symm
            · exact absurd rfl huv.1
          exact ⟨w, mem_filter.mpr ⟨hwT, haw⟩, hPeq.symm⟩
      dsimp only [edgeCnt]
      rw [hunion, card_union_of_disjoint hdisj, hnew_card]
    -- Partition `GT.ConnectedComponent` into `hit = {d | mapC d = ca}` and `miss = {d | mapC d ≠
    -- ca}`
    let hit := (univ : Finset GT.ConnectedComponent).filter fun d ↦ mapC d = ca
    let miss := (univ : Finset GT.ConnectedComponent).filter fun d ↦ mapC d ≠ ca
    have hGT_card : clusterCount n m T = hit.card + miss.card := by
      simpa [clusterCount_eq_card, hit, miss] using
        (card_filter_add_card_filter_not (s := (univ : Finset GT.ConnectedComponent))
          fun d ↦ mapC d = ca).symm
    have hhit_le : hit.card ≤ nbT.card := by
      have hex : ∀ d ∈ hit, ∃ (u : Fin n × Fin m) (hu : u ∈ nbT),
          GT.connectedComponentMk ⟨u, (mem_filter.mp hu).1⟩ = d := by
        intro d hd
        induction d using SimpleGraph.ConnectedComponent.ind with | h v =>
        have hr : GA.Reachable ⟨a, mem_insert_self a T⟩ ⟨v.1, mem_insert_of_mem v.2⟩ :=
          (SimpleGraph.ConnectedComponent.exact (mem_filter.mp hd).2).symm
        obtain ⟨p, hp⟩ := hr.exists_isPath
        cases p with
        | nil => exact absurd v.2 ha
        | @cons _ y _ hay rest =>
          have hyT : y.1 ∈ T := by
            rcases mem_insert.mp y.2 with heq | h
            · exact absurd heq.symm hay.1
            · exact h
          have hnodup := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
          have hall : ∀ z ∈ rest.support, z.1 ∈ T := fun z hz ↦ by
            rcases mem_insert.mp z.2 with heq | h
            · exfalso; apply hnodup.2
              have : z = ⟨a, mem_insert_self a T⟩ := Subtype.ext heq
              rwa [← this]
            · exact h
          have hlift : ∀ {p q : {x // x ∈ insert a T}} (w : GA.Walk p q),
              (∀ z ∈ w.support, z.1 ∈ T) → ∀ (hp' : p.1 ∈ T) (hq' : q.1 ∈ T),
              GT.Reachable ⟨p.1, hp'⟩ ⟨q.1, hq'⟩ := by
            intro p q w hw hp' hq'
            induction w with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x₁ x₂ _ h12 r ihr =>
              have hx2 := hw x₂ (by simp)
              have hedge : GT.Adj ⟨x₁.1, hp'⟩ ⟨x₂.1, hx2⟩ := h12
              exact hedge.reachable.trans (ihr (fun z hz ↦ hw z (by simp [hz])) hx2 hq')
          have hynb : y.1 ∈ nbT := mem_filter.mpr ⟨hyT, hay⟩
          exact ⟨y.1, hynb, SimpleGraph.ConnectedComponent.sound (hlift rest hall hyT v.2)⟩
      let img := nbT.attach.image fun u ↦ GT.connectedComponentMk ⟨u.1, (mem_filter.mp u.2).1⟩
      calc hit.card ≤ img.card := card_le_card fun d hd ↦ by
            rcases hex d hd with ⟨u, hu, rfl⟩
            exact mem_image.mpr ⟨⟨u, hu⟩, mem_attach _ _, rfl⟩
        _ ≤ nbT.attach.card := card_image_le
        _ = nbT.card := card_attach
    -- `miss.image mapC ⊆ univ.erase ca` is equal to `univ.erase ca`, so `GA.card = 1 + (miss.image
    -- mapC).card`
    -- More importantly, `mapC` is INJECTIVE on `miss`!! Because if `mapC d₁ = mapC d₂ ≠ ca`, any
    -- simple walk between `d₁` and `d₂` in `GA` cannot visit `a` (else `mapC d₁ = ca`)!
    have hmiss_inj : Set.InjOn mapC (miss : Set GT.ConnectedComponent) := by
      intro d₁ h₁ d₂ h₂ heq
      induction d₁ using SimpleGraph.ConnectedComponent.ind with | h u₁ =>
      induction d₂ using SimpleGraph.ConnectedComponent.ind with | h u₂ =>
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
      by_cases hvisit : (⟨a, mem_insert_self a T⟩ : {x // x ∈ insert a T}) ∈ p.support
      · exfalso
        have hca : mapC (GT.connectedComponentMk u₁) = ca :=
          SimpleGraph.ConnectedComponent.sound (p.takeUntil _ hvisit).reachable
        exact (mem_filter.mp h₁).2 hca
      · have hall : ∀ z ∈ p.support, z.1 ∈ T := fun z hz ↦ by
          rcases mem_insert.mp z.2 with h0 | h0
          · exfalso; apply hvisit
            have : z = ⟨a, mem_insert_self a T⟩ := Subtype.ext h0; rwa [← this]
          · exact h0
        have hlift : ∀ {x y : {z // z ∈ insert a T}} (w : GA.Walk x y),
            (∀ z ∈ w.support, z.1 ∈ T) → ∀ (hx : x.1 ∈ T) (hy : y.1 ∈ T),
            GT.Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
          intro x y w hw hx hy
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ _ h12 r ihr =>
            have hx2 := hw x₂ (by simp)
            have hedge : GT.Adj ⟨x₁.1, hx⟩ ⟨x₂.1, hx2⟩ := h12
            exact hedge.reachable.trans (ihr (fun z hz ↦ hw z (by simp [hz])) hx2 hy)
        exact SimpleGraph.ConnectedComponent.sound (hlift p hall u₁.2 u₂.2)
    have hGA_ge : miss.card + 1 ≤ clusterCount n m (insert a T) := by
      have hsub : insert ca (miss.image mapC) ⊆ (univ : Finset GA.ConnectedComponent) :=
        subset_univ _
      have hnot : ca ∉ miss.image mapC := by
        intro hm; rcases mem_image.mp hm with ⟨d, hd, hdc⟩
        exact (mem_filter.mp hd).2 hdc
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hnot, card_image_of_injOn hmiss_inj, card_univ] at hc
      exact hc
    dsimp only [edgeCnt] at ih hedge_add ⊢
    omega

/-- **Exact 2D Small-`k` Average Cluster Sizes and Base Cases** (`main.tex:2692–2715`):
`N(n, 0) = 0`, `N(n, k) = 0` (`k > n^2`), `N(n, 1) = n^2`, `c(n, 1) = 1` (`n ≥ 1`),
`c(n, 2) = n^2 (n + 1) / (n^3 + n^2 - 4 n + 2)` (`n ≥ 2`), and
`c(n, 3) = n^2 (n + 1) (n^2 - 2) / (n^5 + n^4 - 10 n^3 + 2 n^2 + 24 n - 16)` (`n ≥ 3`). -/
theorem exact_avgClusterSize_2D_small_k (n : ℕ) :
    totalClusterCount n n 0 = 0 ∧
      (∀ k > n ^ 2, totalClusterCount n n k = 0) ∧
      totalClusterCount n n 1 = n ^ 2 ∧
      (1 ≤ n → avgClusterSize n n 1 = 1) ∧
      (2 ≤ n → avgClusterSize n n 2 =
        (n : ℝ) ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2)) ∧
      (3 ≤ n → avgClusterSize n n 3 =
        (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 2) /
          ((n : ℝ) ^ 5 + (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 +
            24 * (n : ℝ) - 16)) := by
  classical
  let isEdge (P : Finset (Fin n × Fin n)) : Prop :=
    ∃ u ∈ P, ∃ v ∈ P, (mooreGridGraph n n).Adj u v
  let E2 := (statesOfCard n n 2).filter isEdge
  have hE2 : E2.card = 2 * (n - 1) * (n - 1) + 2 * n * (n - 1) :=
    card_mooreGridGraph_edgePairs n
  refine ⟨?_, fun k hk ↦ ?_, ?_, fun h ↦ (avgClusterSize_fundamental_constraints h).2.1,
    fun hn2 ↦ ?_, fun hn3 ↦ ?_⟩
  · have : statesOfCard n n 0 = {∅} := by ext S; simp [statesOfCard_eq_filter]
    simp [totalClusterCount_eq_sum, this, clusterCount_eq_card]
  · have : statesOfCard n n k = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro S hS
      have hc := (mem_filter.mp hS).2
      have hle : S.card ≤ n ^ 2 := (card_le_univ S).trans (by simp [sq])
      omega
    simp [totalClusterCount_eq_sum, this]
  · have h1 : ∀ S ∈ statesOfCard n n 1, clusterCount n n S = 1 := fun S hS ↦ by
      have hc : S.card = 1 := (mem_filter.mp hS).2
      have hne : S.Nonempty := card_pos.mp (by rw [hc]; decide)
      have hb := one_le_clusterCount_and_le_card hne
      omega
    rw [totalClusterCount_eq_sum, sum_congr rfl h1, sum_const, card_statesOfCard,
      _root_.Nat.choose_one_right, smul_eq_mul, mul_one, sq]
  · -- `k = 2`: `clusterCount S = 1` if `isEdge S`, else `2`
    have hcc2 : ∀ S ∈ statesOfCard n n 2, clusterCount n n S = if isEdge S then 1 else 2 := by
      intro S hS
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp hS).2
      split_ifs with he
      · rcases he with ⟨a, ha, b, hb, hab⟩
        have hadj : (mooreGridGraph n n).Adj u v := by
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab.1
          · exact hab
          · exact hab.symm
          · exact absurd rfl hab.1
        set G := (mooreGridGraph n n).induce (({u, v} : Finset _) : Set _)
        let vu : {z // z ∈ ({u, v} : Finset _)} := ⟨u, by simp⟩
        let vv : {z // z ∈ ({u, v} : Finset _)} := ⟨v, by simp⟩
        have hedge : G.Adj vu vv := hadj
        refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk vu, fun c ↦ ?_⟩
        induction c using SimpleGraph.ConnectedComponent.ind with | h x =>
        rcases mem_insert.mp x.2 with hx | hx
        · exact congrArg G.connectedComponentMk (Subtype.ext hx)
        · have hxv : x = vv := Subtype.ext (mem_singleton.mp hx)
          rw [hxv]; exact SimpleGraph.ConnectedComponent.sound hedge.symm.reachable
      · set G := (mooreGridGraph n n).induce (({u, v} : Finset _) : Set _)
        have hno : ∀ x y : {z // z ∈ ({u, v} : Finset _)}, ¬ G.Adj x y := fun x y hxy ↦
          he ⟨x.1, x.2, y.1, y.2, hxy⟩
        have hbij : Fintype.card {z // z ∈ ({u, v} : Finset _)} =
          Fintype.card G.ConnectedComponent :=
          Fintype.card_of_bijective ⟨fun x y h ↦ by
            obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
            cases w with
            | nil => rfl
            | @cons _ _ _ h1 _ => exact absurd h1 (hno _ _), Quot.mk_surjective⟩
        rw [clusterCount_eq_card, ← hbij, Fintype.card_coe, card_pair huv]
    have hN2 : totalClusterCount n n 2 + E2.card = 2 * (n * n).choose 2 := by
      rw [totalClusterCount_eq_sum, sum_congr rfl hcc2]
      have : ∑ x ∈ statesOfCard n n 2, ((if isEdge x then 1 else 2) + (if isEdge x then 1 else 0)) =
          2 * (n * n).choose 2 := by
        calc _ = ∑ _x ∈ statesOfCard n n 2, 2 := sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
          _ = 2 * (n * n).choose 2 := by simp [card_statesOfCard, mul_comm]
      rw [sum_add_distrib] at this
      simpa [E2, sum_filter] using this
    have h2c : (2 * ((n * n).choose 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
      have hn1 : 1 ≤ n * n := by nlinarith
      have hnat : 2 * (n * n).choose 2 = (n * n) * (n * n - 1) := by
        rw [_root_.Nat.choose_two_right, mul_comm,
          _root_.Nat.div_mul_cancel (_root_.Nat.even_mul_pred_self (n * n)).two_dvd]
      have hr := congrArg (Nat.cast (R := ℝ)) hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1] at hr
      simpa [sq] using hr
    have hN2_r : (totalClusterCount n n 2 : ℝ) =
        ((n : ℝ) - 1) * ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2) := by
      have hr := congrArg (Nat.cast (R := ℝ)) hN2
      rw [Nat.cast_add, hE2] at hr
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      push_cast [hsub] at hr
      linarith
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hden_pos : 0 < (n : ℝ) ^ 3 + (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2 := by
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
    rw [avgClusterSize_eq_div, totalClusterSize_eq, hN2_r, Nat.cast_mul, Nat.cast_ofNat, h2c]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  · -- `k = 3`: for every 3-subset `S`, `clusterCount S + e(S) = 3 + isTri(S)`!
    let isTri (S : Finset (Fin n × Fin n)) : Prop :=
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (mooreGridGraph n n).Adj u v
    let eOf (S : Finset (Fin n × Fin n)) : ℕ := ((S.powersetCard 2).filter isEdge).card
    have hcc3 : ∀ S ∈ statesOfCard n n 3,
        clusterCount n n S + eOf S = 3 + (if isTri S then 1 else 0) := by
      intro S hS
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp (mem_filter.mp hS).2
      have hpow : ({a, b, c} : Finset _).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
        ext P; simp only [mem_powersetCard, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hsub, hc2⟩
          obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hc2
          have hx := hsub (mem_insert_self x {y})
          have hy := hsub (mem_insert_of_mem (mem_singleton_self y))
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (pair_comm _ _)
          · exact absurd rfl hxy
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl (pair_comm _ _))
          · exact Or.inr (Or.inr (pair_comm _ _))
          · exact absurd rfl hxy
        · rintro (rfl | rfl | rfl)
          · exact ⟨fun x hx ↦ by simp at hx ⊢; tauto, card_pair hab⟩
          · exact ⟨fun x hx ↦ by simp at hx ⊢; tauto, card_pair hac⟩
          · exact ⟨fun x hx ↦ by simp at hx ⊢; tauto, card_pair hbc⟩
      have hne1 : ({a, b} : Finset _) ≠ {a, c} := fun h ↦ by
        have : b ∈ ({a, c} : Finset _) := h ▸ by simp
        simp [hab.symm, hbc] at this
      have hne2 : ({a, b} : Finset _) ≠ {b, c} := fun h ↦ by
        have : a ∈ ({b, c} : Finset _) := h ▸ by simp
        simp [hab, hac] at this
      have hne3 : ({a, c} : Finset _) ≠ {b, c} := fun h ↦ by
        have : a ∈ ({b, c} : Finset _) := h ▸ by simp
        simp [hab, hac] at this
      have hpair_e : ∀ {x y : Fin n × Fin n}, x ≠ y →
          (isEdge {x, y} ↔ (mooreGridGraph n n).Adj x y) := fun {x y} _ ↦ by
        refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun h ↦ ⟨x, by simp, y, by simp, h⟩⟩
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv.1
        · exact huv
        · exact huv.symm
        · exact absurd rfl huv.1
      have he_eq : eOf {a, b, c} =
          (if (mooreGridGraph n n).Adj a b then 1 else 0) +
          (if (mooreGridGraph n n).Adj a c then 1 else 0) +
          (if (mooreGridGraph n n).Adj b c then 1 else 0) := by
        simp only [eOf, hpow, card_filter]
        rw [sum_insert (by simp [hne1, hne2]), sum_insert (by simp [hne3]), sum_singleton,
          if_congr (hpair_e hab) rfl rfl, if_congr (hpair_e hac) rfl rfl,
          if_congr (hpair_e hbc) rfl rfl, add_assoc]
      have htri_iff : isTri {a, b, c} ↔
          (mooreGridGraph n n).Adj a b ∧ (mooreGridGraph n n).Adj a c ∧
            (mooreGridGraph n n).Adj b c := by
        refine ⟨fun h ↦ ⟨h a (by simp) b (by simp) hab, h a (by simp) c (by simp) hac,
          h b (by simp) c (by simp) hbc⟩, fun ⟨h1, h2, h3⟩ u hu v hv huv ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first | exact absurd rfl huv | exact h1 | exact h1.symm | exact h2 |
          exact h2.symm | exact h3 | exact h3.symm
      set G := (mooreGridGraph n n).induce (({a, b, c} : Finset _) : Set _)
      let va : {x // x ∈ ({a, b, c} : Finset _)} := ⟨a, by simp⟩
      let vb : {x // x ∈ ({a, b, c} : Finset _)} := ⟨b, by simp⟩
      let vc : {x // x ∈ ({a, b, c} : Finset _)} := ⟨c, by simp⟩
      have hverts : ∀ x : {z // z ∈ ({a, b, c} : Finset _)}, x = va ∨ x = vb ∨ x = vc := fun x ↦ by
        have hx := x.2; simp only [mem_insert, mem_singleton] at hx
        rcases hx with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
      have hcc1_of : (G.Reachable va vb ∧ G.Reachable va vc) → clusterCount n n {a, b, c} = 1 := by
        rintro ⟨hrb, hrc⟩
        refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk va, fun d ↦ ?_⟩
        induction d using SimpleGraph.ConnectedComponent.ind with | h x =>
        have hax : G.Reachable va x := by
          rcases hverts x with rfl | rfl | rfl
          · exact .refl _
          · exact hrb
          · exact hrc
        exact SimpleGraph.ConnectedComponent.sound hax.symm
      have hcc2_of : ∀ (x y z : {w // w ∈ ({a, b, c} : Finset _)}),
          (∀ w, w = x ∨ w = y ∨ w = z) → G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
          clusterCount n n {a, b, c} = 2 := by
        intro x y z hall hxy hxz hyz
        have hnot_z : ¬ G.Reachable x z := by
          rintro ⟨w⟩
          have hstay : ∀ {p q} (r : G.Walk p q), (p = x ∨ p = y) → (q = x ∨ q = y) := by
            intro p q r hp; induction r with
            | nil => exact hp
            | @cons s t _ hst _ ihr =>
              refine ihr ?_
              rcases hall t with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exfalso
                rcases hp with rfl | rfl
                · exact hxz hst
                · exact hyz hst
          rcases hstay w (Or.inl rfl) with hzx | hzy
          · exact hyz (hzx ▸ hxy.symm)
          · exact hxz (hzy ▸ hxy)
        have huniv : (univ : Finset G.ConnectedComponent) =
            {G.connectedComponentMk x, G.connectedComponentMk z} := by
          ext d; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          induction d using SimpleGraph.ConnectedComponent.ind with | h w =>
          rcases hall w with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl (SimpleGraph.ConnectedComponent.sound hxy.symm.reachable)
          · exact Or.inr rfl
        rw [clusterCount_eq_card, ← card_univ, huniv, card_pair fun h ↦
          hnot_z (SimpleGraph.ConnectedComponent.exact h)]
      have hcc3_of : ¬ G.Adj va vb → ¬ G.Adj va vc → ¬ G.Adj vb vc →
          clusterCount n n {a, b, c} = 3 := by
        intro n1 n2 n3
        have hno : ∀ x y : {w // w ∈ ({a, b, c} : Finset _)}, ¬ G.Adj x y := fun x y h ↦ by
          rcases hverts x with rfl | rfl | rfl <;> rcases hverts y with rfl | rfl | rfl
          · exact h.ne rfl
          · exact n1 h
          · exact n2 h
          · exact n1 h.symm
          · exact h.ne rfl
          · exact n3 h
          · exact n2 h.symm
          · exact n3 h.symm
          · exact h.ne rfl
        have hsep : ∀ {x y : {w // w ∈ ({a, b, c} : Finset _)}},
            G.connectedComponentMk x = G.connectedComponentMk y → x = y := fun h ↦ by
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
          cases w with | nil => rfl | @cons _ _ _ h1 _ => exact absurd h1 (hno _ _)
        have huniv : (univ : Finset G.ConnectedComponent) =
            {G.connectedComponentMk va, G.connectedComponentMk vb,
              G.connectedComponentMk vc} := by
          ext d; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          induction d using SimpleGraph.ConnectedComponent.ind with | h w =>
          rcases hverts w with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hcab : G.connectedComponentMk va ≠ G.connectedComponentMk vb :=
          fun h ↦ hab (congrArg Subtype.val (hsep h))
        have hcac : G.connectedComponentMk va ≠ G.connectedComponentMk vc :=
          fun h ↦ hac (congrArg Subtype.val (hsep h))
        have hcbc : G.connectedComponentMk vb ≠ G.connectedComponentMk vc :=
          fun h ↦ hbc (congrArg Subtype.val (hsep h))
        have hna : G.connectedComponentMk va ∉
            ({G.connectedComponentMk vb, G.connectedComponentMk vc} : Finset _) := by
          simp only [mem_insert, mem_singleton, not_or]; exact ⟨hcab, hcac⟩
        rw [clusterCount_eq_card, ← card_univ, huniv, card_insert_of_notMem hna, card_pair hcbc]
      have hverts_acb : ∀ w, w = va ∨ w = vc ∨ w = vb := fun w ↦ by
        rcases hverts w with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      have hverts_bca : ∀ w, w = vb ∨ w = vc ∨ w = va := fun w ↦ by
        rcases hverts w with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      rw [he_eq, if_congr htri_iff rfl rfl]
      by_cases e1 : (mooreGridGraph n n).Adj a b <;>
        by_cases e2 : (mooreGridGraph n n).Adj a c <;>
        by_cases e3 : (mooreGridGraph n n).Adj b c <;>
        simp only [e1, e2, e3, and_self, and_false, false_and, ↓reduceIte]
      · have g1 : G.Adj va vb := e1; have g2 : G.Adj va vc := e2
        rw [hcc1_of ⟨g1.reachable, g2.reachable⟩]
      · have g1 : G.Adj va vb := e1; have g2 : G.Adj va vc := e2
        rw [hcc1_of ⟨g1.reachable, g2.reachable⟩]
      · have g1 : G.Adj va vb := e1; have g3 : G.Adj vb vc := e3
        rw [hcc1_of ⟨g1.reachable, g1.reachable.trans g3.reachable⟩]
      · rw [hcc2_of va vb vc hverts e1 e2 e3]
      · have g2 : G.Adj va vc := e2; have g3 : G.Adj vc vb := e3.symm
        rw [hcc1_of ⟨g2.reachable.trans g3.reachable, g2.reachable⟩]
      · rw [hcc2_of va vc vb hverts_acb e2 e1 (fun h ↦ e3 h.symm)]
      · rw [hcc2_of vb vc va hverts_bca e3 (fun h ↦ e1 h.symm) (fun h ↦ e2 h.symm)]
      · rw [hcc3_of e1 e2 e3]
    -- Double-count `∑_{S ∈ statesOfCard n n 3} eOf S = E2.card * (n * n - 2)`
    have hsum_e : ∑ S ∈ statesOfCard n n 3, eOf S = E2.card * (n * n - 2) := by
      have hrewrite : ∑ S ∈ statesOfCard n n 3, eOf S =
          ∑ P ∈ E2, ((statesOfCard n n 3).filter fun S ↦ P ⊆ S).card := by
        simp only [eOf, card_eq_sum_ones]
        trans ∑ S ∈ statesOfCard n n 3, ∑ P ∈ E2, if P ⊆ S then 1 else 0
        · refine sum_congr rfl fun S _ ↦ ?_
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ ↦ rfl
          ext P; simp [E2, statesOfCard_eq_filter, mem_powersetCard]; tauto
        · rw [sum_comm]
          exact sum_congr rfl fun P _ ↦ by simp
      rw [hrewrite]
      have hfiber : ∀ P ∈ E2, ((statesOfCard n n 3).filter fun S ↦ P ⊆ S).card = n * n - 2 := by
        intro P hP
        have hP2 : P.card = 2 := (mem_filter.mp (mem_filter.mp hP).1).2
        refine (card_bij (fun x _ ↦ insert x P) (fun x hx ↦ ?_) (fun x₁ h₁ x₂ h₂ h ↦ ?_)
          fun S hS ↦ ?_).symm.trans (by rw [card_sdiff_of_subset (subset_univ P), card_univ,
            Fintype.card_prod, Fintype.card_fin, hP2])
        · have hxP : x ∉ P := (mem_sdiff.mp hx).2
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [card_insert_of_notMem hxP, hP2]⟩,
            subset_insert x P⟩
        · have : x₁ ∈ insert x₂ P := h ▸ mem_insert_self x₁ P
          rcases mem_insert.mp this with h0 | h0
          · exact h0
          · exact absurd h0 (mem_sdiff.mp h₁).2
        · rcases mem_filter.mp hS with ⟨hSc, hPS⟩
          have hd : (S \ P).card = 1 := by
            rw [card_sdiff_of_subset hPS, (mem_filter.mp hSc).2, hP2]
          obtain ⟨x, hx⟩ := card_eq_one.mp hd
          have hx_mem := mem_sdiff.mp (hx ▸ mem_singleton_self x)
          refine ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx_mem.2⟩, ?_⟩
          ext y; simp only [mem_insert]
          constructor
          · rintro (rfl | hyP)
            · exact hx_mem.1
            · exact hPS hyP
          · intro hyS
            by_cases hyP : y ∈ P
            · exact Or.inr hyP
            · left; exact mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hyS, hyP⟩)
      rw [sum_congr rfl hfiber, sum_const, smul_eq_mul]
    have hsum_all : totalClusterCount n n 3 + E2.card * (n * n - 2) =
        3 * (n * n).choose 3 + 4 * (n - 1) * (n - 1) := by
      have hs := sum_congr rfl hcc3
      rw [sum_add_distrib, sum_add_distrib] at hs
      simp only [hsum_e, sum_const, card_statesOfCard, smul_eq_mul, mul_comm _ 3,
        ← card_filter] at hs
      rw [card_mooreGridGraph_triangles (by omega : 2 ≤ n)] at hs
      exact hs
    have h6c : (6 * (n * n).choose 3 : ℝ) =
        (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 - 2) := by
      have hnat : (n * n).choose 3 * 6 = (n * n) * (n * n - 1) * (n * n - 2) := by
        simpa [_root_.Nat.descFactorial_succ, _root_.Nat.descFactorial_zero,
          show (3 : ℕ).factorial = 6 by rfl, mul_assoc, mul_left_comm, mul_comm] using
          _root_.Nat.choose_mul_factorial_mul_factorial (show 3 ≤ n * n by nlinarith) |> fun _ ↦
          (_root_.Nat.descFactorial_eq_factorial_mul_choose (n * n) 3).symm
      have hr := congrArg (Nat.cast (R := ℝ)) hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ n * n),
        Nat.cast_sub (by nlinarith : 2 ≤ n * n)] at hr
      push_cast at hr
      linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
    have h2N3 : 2 * (totalClusterCount n n 3 : ℝ) =
        ((n : ℝ) - 1) * ((n : ℝ) ^ 5 + (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 +
          2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 16) := by
      have hr := congrArg (Nat.cast (R := ℝ)) hsum_all
      rw [hE2] at hr
      have hs1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hs2 : ((n * n - 2 : ℕ) : ℝ) = (n : ℝ) * (n : ℝ) - 2 :=
        by rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
      push_cast [hs1, hs2] at hr
      linarith
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hden_pos : 0 < (n : ℝ) ^ 5 + (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 +
        2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 16 := by
      have : (n : ℝ) ^ 5 + (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 16 =
          ((n : ℝ) - 3) * ((n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 48) +
            128 := by ring
      rw [this]
      have : 0 ≤ (n : ℝ) - 3 := by linarith
      positivity
    rw [avgClusterSize_eq_div, totalClusterSize_eq]
    have h3c : ((3 * (n * n).choose 3 : ℕ) : ℝ) =
        (1 / 2) * ((n : ℝ) - 1) * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 2)) := by
      push_cast; linarith
    have hN3 : (totalClusterCount n n 3 : ℝ) =
        (1 / 2) * ((n : ℝ) - 1) * ((n : ℝ) ^ 5 + (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 +
          2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 16) := by linarith
    rw [h3c, hN3]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp

/-- **Exact 2D Subquadratic Average Cluster-Size Limit** (`main.tex:3337–3405`): for any sequence
`k : ℕ → ℕ` with eventually `1 ≤ k n` and `(k n : ℝ) = o(n^2)` (in particular for `k = o(n)`), the
exact combinatorial 2D average cluster size satisfies `lim_{n → ∞} avgClusterSize n n (k n) = 1`. -/
theorem tendsto_avgClusterSize_2D_of_isLittleO {k : ℕ → ℕ}
    (hk1 : ∀ᶠ n in atTop, 1 ≤ k n)
    (hko : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ ↦ avgClusterSize n n (k n)) atTop (𝓝 1) := by
  classical
  have hdiv0 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    hko.tendsto_div_nhds_zero
  have hub_lim : Tendsto (fun n : ℕ ↦ 1 / (1 - 4 * ((k n : ℝ) / (n : ℝ) ^ 2))) atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv0.const_mul 4)) (by norm_num) using 2
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (1 : ℝ))) hub_lim ?_ ?_
  · filter_upwards [hk1, hdiv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      eventually_ge_atTop 2] with n h1 hlt hn
    have hkn : k n ≤ n ^ 2 := by
      have hnsq : 0 < (n : ℝ) ^ 2 := by positivity
      have : (k n : ℝ) < (n : ℝ) ^ 2 := by linarith [(div_lt_iff₀ hnsq).mp hlt]
      exact_mod_cast this.le
    exact ((avgClusterSize_fundamental_constraints (by omega)).2.2.2 (k n) h1 hkn).1
  · filter_upwards [hk1, hdiv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      eventually_ge_atTop 2] with n h1 hlt hn
    rcases eq_or_lt_of_le h1 with heq1 | hk2
    · have hc1 : avgClusterSize n n (k n) = 1 :=
        heq1 ▸ (avgClusterSize_fundamental_constraints (by omega)).2.1
      rw [hc1, le_div_iff₀ (by linarith)]
      have : 0 ≤ (k n : ℝ) / (n : ℝ) ^ 2 := by positivity
      linarith
    · have hnsq_pos : 0 < (n : ℝ) ^ 2 := by positivity
      have hkn_lt : (k n : ℝ) < (1 / 8) * (n : ℝ) ^ 2 := (div_lt_iff₀ hnsq_pos).mp hlt
      have hkn : k n ≤ n * n := by
        have : (k n : ℝ) ≤ ((n * n : ℕ) : ℝ) := by push_cast; nlinarith
        exact_mod_cast this
      -- Double-count induced edges across `S ∈ statesOfCard n n (k n)`
      let isEdge (P : Finset (Fin n × Fin n)) : Prop :=
        ∃ u ∈ P, ∃ v ∈ P, (mooreGridGraph n n).Adj u v
      let E2 := (statesOfCard n n 2).filter isEdge
      have hforest : totalClusterSize n n (k n) ≤
          totalClusterCount n n (k n) + E2.card * (n * n - 2).choose (k n - 2) := by
        have hs : ∑ S ∈ statesOfCard n n (k n), S.card ≤
            ∑ S ∈ statesOfCard n n (k n),
              (clusterCount n n S + ((S.powersetCard 2).filter isEdge).card) :=
          sum_le_sum fun S _ ↦ card_le_clusterCount_add_edges S
        rw [sum_add_distrib] at hs
        have hsum_e : ∑ S ∈ statesOfCard n n (k n), ((S.powersetCard 2).filter isEdge).card =
            E2.card * (n * n - 2).choose (k n - 2) := by
          have hrw : ∑ S ∈ statesOfCard n n (k n), ((S.powersetCard 2).filter isEdge).card =
              ∑ P ∈ E2, ((statesOfCard n n (k n)).filter fun S ↦ P ⊆ S).card := by
            simp only [card_eq_sum_ones]
            trans ∑ S ∈ statesOfCard n n (k n), ∑ P ∈ E2, if P ⊆ S then 1 else 0
            · refine sum_congr rfl fun S _ ↦ by
                rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
                ext P; simp [E2, statesOfCard_eq_filter, mem_powersetCard]; tauto
            · rw [sum_comm]; exact sum_congr rfl fun P _ ↦ by simp
          rw [hrw]
          have hfib : ∀ P ∈ E2, ((statesOfCard n n (k n)).filter fun S ↦ P ⊆ S).card =
              (n * n - 2).choose (k n - 2) := by
            intro P hP
            have hP2 : P.card = 2 := (mem_filter.mp (mem_filter.mp hP).1).2
            refine (card_bij (fun T _ ↦ P ∪ T) (fun T hT ↦ ?_) (fun T₁ h₁ T₂ h₂ h ↦ ?_)
              fun S hS ↦ ⟨S \ P, ?_, union_sdiff_of_subset (mem_filter.mp hS).2⟩).symm.trans
              (by rw [card_powersetCard, card_sdiff_of_subset (subset_univ P), card_univ,
                Fintype.card_prod, Fintype.card_fin, hP2])
            · rcases mem_powersetCard.mp hT with ⟨hTsub, hTc⟩
              have hd : Disjoint P T := disjoint_left.mpr fun x hxP hxT ↦
                (mem_sdiff.mp (hTsub hxT)).2 hxP
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
                rw [card_union_of_disjoint hd, hP2, hTc]; omega⟩, subset_union_left⟩
            · have hd1 : Disjoint P T₁ := disjoint_left.mpr fun x hxP hxT ↦
                (mem_sdiff.mp ((mem_powersetCard.mp h₁).1 hxT)).2 hxP
              have hd2 : Disjoint P T₂ := disjoint_left.mpr fun x hxP hxT ↦
                (mem_sdiff.mp ((mem_powersetCard.mp h₂).1 hxT)).2 hxP
              ext x; constructor <;> intro hx
              · rcases mem_union.mp (h ▸ mem_union_right P hx) with hP' | h2
                · exact absurd hx (disjoint_left.mp hd1 hP')
                · exact h2
              · rcases mem_union.mp (h.symm ▸ mem_union_right P hx) with hP' | h1
                · exact absurd hx (disjoint_left.mp hd2 hP')
                · exact h1
            · rcases mem_filter.mp hS with ⟨hSc, hPS⟩
              exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) Subset.rfl,
                by rw [card_sdiff_of_subset hPS, (mem_filter.mp hSc).2, hP2]⟩
          rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
        simpa [totalClusterSize_eq_sum, totalClusterCount_eq_sum, hsum_e] using hs
      have hn4 : 4 ≤ n * n := by nlinarith
      -- Binomial identity: `n^2 * (n^2 - 1) * C(n^2 - 2, k - 2) = k * (k - 1) * C(n^2, k)`
      have habs : ∀ a b : ℕ, (a + 1) * a.choose b = (a + 1).choose (b + 1) * (b + 1) := by
        intro a; induction a with
        | zero =>
          intro b; cases b with
          | zero => simp
          | succ b =>
            rw [_root_.Nat.choose_eq_zero_of_lt (by omega : 0 < b + 1),
              _root_.Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
            simp
        | succ a ih =>
          intro b; cases b with
          | zero => simp
          | succ b =>
            rw [_root_.Nat.choose_succ_succ (a + 1) (b + 1)]
            change (a + 1 + 1) * (a + 1).choose (b + 1) =
              ((a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1)) * (b + 1 + 1)
            rw [_root_.Nat.add_mul ((a + 1).choose (b + 1)), ← ih (b + 1)]
            have h0 := ih b
            have hcs := _root_.Nat.choose_succ_succ a b
            calc (a + 1 + 1) * (a + 1).choose (b + 1)
                = (a + 1) * (a + 1).choose (b + 1) + (a + 1).choose (b + 1) := by ring
              _ = (a + 1) * (a.choose b + a.choose (b + 1)) + (a + 1).choose (b + 1) := by
                  rw [hcs]
              _ = (a + 1) * a.choose b + (a + 1).choose (b + 1) +
                  (a + 1) * a.choose (b + 1) := by ring
              _ = (a + 1).choose (b + 1) * (b + 1) + (a + 1).choose (b + 1) +
                  (a + 1) * a.choose (b + 1) := by rw [h0]
              _ = (a + 1).choose (b + 1) * (b + 1 + 1) + (a + 1) * a.choose (b + 1) := by ring
      have hbin : (n * n) * (n * n - 1) * (n * n - 2).choose (k n - 2) =
          k n * (k n - 1) * (n * n).choose (k n) := by
        obtain ⟨M, hM⟩ : ∃ M, n * n = M + 2 := ⟨n * n - 2, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j, k n = j + 2 := ⟨k n - 2, by omega⟩
        rw [hM, hj]
        simp only [add_tsub_cancel_right, show M + 2 - 1 = M + 1 by omega,
          show j + 2 - 1 = j + 1 by omega]
        calc (M + 2) * (M + 1) * M.choose j
            = (M + 2) * ((M + 1) * M.choose j) := by ring
          _ = (M + 2) * ((M + 1).choose (j + 1) * (j + 1)) := by rw [habs M j]
          _ = ((M + 2) * (M + 1).choose (j + 1)) * (j + 1) := by ring
          _ = (j + 2) * (j + 1) * (M + 2).choose (j + 2) := by rw [habs (M + 1) (j + 1)]; ring
      have hE2_le : E2.card ≤ 4 * (n * n - 1) := by
        rw [card_mooreGridGraph_edgePairs]
        have : 1 ≤ n := by omega
        zify [this, show 1 ≤ n * n by omega]
        nlinarith
      have hedge_ub : ((E2.card * (n * n - 2).choose (k n - 2) : ℕ) : ℝ) ≤
          4 * ((k n : ℝ) / (n : ℝ) ^ 2) * (totalClusterSize n n (k n) : ℝ) := by
        rw [totalClusterSize_eq, Nat.cast_mul, Nat.cast_mul]
        have hbin_r := congrArg (Nat.cast (R := ℝ)) hbin
        simp only [Nat.cast_mul] at hbin_r
        have hM1_pos : (0 : ℝ) < ((n * n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < n * n - 1 by omega)
        have hE_r : (E2.card : ℝ) ≤ 4 * ((n * n - 1 : ℕ) : ℝ) := by exact_mod_cast hE2_le
        have hkm1 : ((k n - 1 : ℕ) : ℝ) ≤ (k n : ℝ) := by
          exact_mod_cast _root_.Nat.sub_le (k n) 1
        rw [← sq (n : ℝ)] at hbin_r
        have hc_eq : ((n * n - 2).choose (k n - 2) : ℝ) =
            (k n : ℝ) * ((k n - 1 : ℕ) : ℝ) * ((n * n).choose (k n) : ℝ) /
              ((n : ℝ) ^ 2 * ((n * n - 1 : ℕ) : ℝ)) :=
          (eq_div_iff (by positivity)).mpr (by linarith)
        rw [hc_eq]
        calc (E2.card : ℝ) * ((k n : ℝ) * ((k n - 1 : ℕ) : ℝ) * ((n * n).choose (k n) : ℝ) /
                ((n : ℝ) ^ 2 * ((n * n - 1 : ℕ) : ℝ)))
            ≤ 4 * ((n * n - 1 : ℕ) : ℝ) *
                ((k n : ℝ) * (k n : ℝ) * ((n * n).choose (k n) : ℝ) /
                  ((n : ℝ) ^ 2 * ((n * n - 1 : ℕ) : ℝ))) := by
              gcongr
          _ = 4 * ((k n : ℝ) / (n : ℝ) ^ 2) * ((k n : ℝ) * ((n * n).choose (k n) : ℝ)) := by
              field_simp
      have hf_r : (totalClusterSize n n (k n) : ℝ) ≤
          (totalClusterCount n n (k n) : ℝ) +
            4 * ((k n : ℝ) / (n : ℝ) ^ 2) * (totalClusterSize n n (k n) : ℝ) := by
        have hf0 : (totalClusterSize n n (k n) : ℝ) ≤
            ((totalClusterCount n n (k n) + E2.card * (n * n - 2).choose (k n - 2) : ℕ) : ℝ) := by
          exact_mod_cast hforest
        rw [Nat.cast_add] at hf0; linarith
      have hS_pos : 0 < (totalClusterSize n n (k n) : ℝ) := by
        rw [totalClusterSize_eq]; exact_mod_cast mul_pos (by omega) (_root_.Nat.choose_pos hkn)
      have hN_lb : (1 - 4 * ((k n : ℝ) / (n : ℝ) ^ 2)) * (totalClusterSize n n (k n) : ℝ) ≤
          (totalClusterCount n n (k n) : ℝ) := by linarith
      have h1_4_pos : 0 < 1 - 4 * ((k n : ℝ) / (n : ℝ) ^ 2) := by linarith
      have hN_pos : 0 < (totalClusterCount n n (k n) : ℝ) :=
        lt_of_lt_of_le (mul_pos h1_4_pos hS_pos) hN_lb
      rw [avgClusterSize_eq_div, div_le_div_iff₀ hN_pos h1_4_pos, one_mul, mul_comm]
      exact hN_lb


end Papers.arxiv_2410_11874
