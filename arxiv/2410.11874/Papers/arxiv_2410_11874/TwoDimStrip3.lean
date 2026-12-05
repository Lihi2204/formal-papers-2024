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

public import Papers.arxiv_2410_11874.TwoDimDuality

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2-Dimensional `(n, 3)` Strip Enumeration and `P(2, j)`, `P(3, j)` Interpolants (§5.2 of
`arXiv:2410.11874`)

This module proves the exact `(m + 1)`-element von Neumann blocking-set formula for general `m ≥ 3`,
all six exact `(n, 3)` strip terminal-state formulas `p_{n, 3}(n, 3 n - d)` for `d = 0..5`
(`main.tex:3108–3115`), and the exact Lagrange interpolating polynomials `P(2, j)` and `P(3, j)`
with their factorizations (`main.tex:2947–2972`), all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_11874

open Finset PaperLib

/-- Count `(m + 1)`-element blocking sets in `Fin n × Fin m` (`m ≥ 3, n ≥ 1`):
`n * (n * m - m) + 2 * (m - 2) * (n - 1)` (specializing to `m = 3` at `main.tex:3112` and `m = 4`
at `main.tex:3127`). -/
theorem card_blocking_succ {n m : ℕ} (hn : 1 ≤ n) (hm : 3 ≤ m) :
    (blockingStates n m (m + 1)).card =
      n * (n * m - m) + 2 * (m - 2) * (n - 1) := by
  classical
  have hblk_eq :
      blockingStates n m (m + 1) = (statesOfCard n m (m + 1)).filter (vonNeumannBlocksLR n m) := by
    ext E; simp
  rw [hblk_eq]
  let fullRow (r : Fin n) : Finset (Fin n × Fin m) := univ.image fun c : Fin m ↦ (r, c)
  have hrow_card : ∀ r, (fullRow r).card = m := fun r ↦ by
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, card_fin]
  let hasRow (E : Finset (Fin n × Fin m)) : Prop := ∃ r : Fin n, fullRow r ⊆ E
  let B := (statesOfCard n m (m + 1)).filter (vonNeumannBlocksLR n m)
  let B1 := B.filter hasRow
  let B2 := B.filter fun E ↦ ¬ hasRow E
  have hpart : B.card = B1.card + B2.card := (card_filter_add_card_filter_not hasRow).symm
  -- `B1` bijects with `(r, x)` where `r : Fin n` and `x ∉ fullRow r` (since `m + 1 < 2 * m`!)
  have hB1 : B1.card = n * (n * m - m) := by
    let pairs := (univ : Finset (Fin n × (Fin n × Fin m))).filter fun p ↦ p.2.1 ≠ p.1
    have hbij : pairs.card = B1.card := by
      refine card_bij (fun p _ ↦ insert p.2 (fullRow p.1)) (fun p hp ↦ ?_)
        (fun p₁ h₁ p₂ h₂ heq ↦ ?_) fun E hE ↦ ?_
      · have hne_r : p.2.1 ≠ p.1 := (mem_filter.mp hp).2
        have hnot : p.2 ∉ fullRow p.1 := by
          intro hm'; rcases mem_image.mp hm' with ⟨_, _, h⟩; exact hne_r (Prod.mk.inj h).1.symm
        have hblk : vonNeumannBlocksLR n m (insert p.2 (fullRow p.1)) := by
          set Ep : Finset (Fin n × Fin m) := insert p.2 (fullRow p.1)
          have hreach : ∀ (k : ℕ) (hk : k < m),
              ((vonNeumannGridGraph n m).induce (Ep : Set _)).Reachable
                ⟨(p.1, ⟨0, by omega⟩), mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))⟩
                ⟨(p.1, ⟨k, hk⟩), mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))⟩ := by
            intro k; induction k with
            | zero => intro _; exact .refl _
            | succ k ih =>
              intro hk; refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
              change |(p.1 : ℤ) - (p.1 : ℤ)| + |(k : ℤ) - ((k + 1 : ℕ) : ℤ)| = 1
              rw [sub_self, abs_zero, zero_add,
                show (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 by push_cast; ring]
              norm_num
          exact ⟨_, _, rfl, rfl, hreach (m - 1) (by omega)⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          by rw [card_insert_of_notMem hnot, hrow_card]⟩, hblk⟩, p.1, subset_insert _ _⟩
      · have hne1 := (mem_filter.mp h₁).2
        have hne2 := (mem_filter.mp h₂).2
        have hr : p₁.1 = p₂.1 := by
          by_contra hrr
          have hdisj : Disjoint (fullRow p₁.1) (fullRow p₂.1) := disjoint_left.mpr fun z a b ↦ by
            rcases mem_image.mp a with ⟨_, _, ha⟩; rcases mem_image.mp b with ⟨_, _, hb⟩
            exact hrr ((Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm)
          have hsub : fullRow p₁.1 ∪ fullRow p₂.1 ⊆ insert p₁.2 (fullRow p₁.1) :=
            union_subset (subset_insert _ _) (heq ▸ subset_insert _ _)
          have hc := card_le_card hsub
          rw [card_union_of_disjoint hdisj, hrow_card, hrow_card] at hc
          have hle := (card_insert_le p₁.2 (fullRow p₁.1)).trans (by rw [hrow_card])
          omega
        rcases p₁ with ⟨r₁, x₁⟩; rcases p₂ with ⟨r₂, x₂⟩
        dsimp at hr hne1 hne2 heq; subst hr
        have hx1 : x₁ ∈ insert x₂ (fullRow r₁) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hx1 with rfl | hrow
        · rfl
        · rcases mem_image.mp hrow with ⟨_, _, h⟩; exact absurd (Prod.mk.inj h).1.symm hne1
      · rcases mem_filter.mp hE with ⟨hEB, r, hrsub⟩
        have hd : (E \ fullRow r).card = 1 := by
          rw [card_sdiff_of_subset hrsub, (mem_filter.mp (mem_filter.mp hEB).1).2, hrow_card]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hd
        have hxm := mem_sdiff.mp (hx ▸ mem_singleton_self x)
        have hxr : x.1 ≠ r := fun h ↦ hxm.2 (mem_image.mpr ⟨x.2, mem_univ _, Prod.ext h.symm rfl⟩)
        refine ⟨(r, x), mem_filter.mpr ⟨mem_univ _, hxr⟩, ?_⟩
        ext y; simp only [mem_insert]
        exact ⟨fun h ↦ by
            rcases h with rfl | hy
            · exact hxm.1
            · exact hrsub hy,
          fun hy ↦ if hyr : y ∈ fullRow r then Or.inr hyr
            else Or.inl (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hy, hyr⟩))⟩
    rw [← hbij]
    have hfib : pairs.card =
        ∑ r : Fin n, ((univ : Finset (Fin n × Fin m)).filter fun x ↦ x.1 ≠ r).card := by
      simp only [pairs, card_filter]
      rw [Fintype.sum_prod_type]
    have hcard_ne : ∀ r : Fin n,
        ((univ : Finset (Fin n × Fin m)).filter fun x ↦ x.1 ≠ r).card = n * m - m := fun r ↦ by
      have heq : ((univ : Finset (Fin n × Fin m)).filter fun x ↦ x.1 ≠ r) = univ \ fullRow r := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_sdiff, fullRow, mem_image]
        exact ⟨fun h ⟨_, heq⟩ ↦ h (Prod.mk.inj heq).1.symm,
          fun h hr' ↦ h ⟨x.2, Prod.ext hr'.symm rfl⟩⟩
      rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, hrow_card]
    rw [hfib, sum_congr rfl fun r _ ↦ hcard_ne r, sum_const, card_fin, smul_eq_mul]
  -- `B2` bijects with `(k, r, dir) ∈ Fin (m - 2) × Fin (n - 1) × Bool`: single vertical step at
  -- interior col `k + 1`!
  have hB2 : B2.card = 2 * (m - 2) * (n - 1) := by
    let bend (t : Fin (m - 2) × Fin (n - 1) × Bool) : Finset (Fin n × Fin m) :=
      let c0 : ℕ := t.1.1 + 1
      let r1 : Fin n := if t.2.2 then ⟨t.2.1.1, by omega⟩ else ⟨t.2.1.1 + 1, by omega⟩
      let r2 : Fin n := if t.2.2 then ⟨t.2.1.1 + 1, by omega⟩ else ⟨t.2.1.1, by omega⟩
      ((univ.filter fun c : Fin m ↦ (c : ℕ) ≤ c0).image fun c ↦ (r1, c)) ∪
        ((univ.filter fun c : Fin m ↦ c0 ≤ (c : ℕ)).image fun c ↦ (r2, c))
    have hmem_bend : ∀ t (p : Fin n × Fin m),
        let c0 := t.1.1 + 1
        let r1 : Fin n := if t.2.2 then ⟨t.2.1.1, by omega⟩ else ⟨t.2.1.1 + 1, by omega⟩
        let r2 : Fin n := if t.2.2 then ⟨t.2.1.1 + 1, by omega⟩ else ⟨t.2.1.1, by omega⟩
        p ∈ bend t ↔ (p.1 = r1 ∧ (p.2 : ℕ) ≤ c0) ∨ (p.1 = r2 ∧ c0 ≤ (p.2 : ℕ)) := by
      intro t p; simp only [bend, mem_union, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
        · exact Or.inl ⟨rfl, hc⟩
        · exact Or.inr ⟨rfl, hc⟩
      · rintro (⟨h1, hc⟩ | ⟨h2, hc⟩)
        · exact Or.inl ⟨p.2, hc, Prod.ext h1.symm rfl⟩
        · exact Or.inr ⟨p.2, hc, Prod.ext h2.symm rfl⟩
    have hbij : (univ : Finset (Fin (m - 2) × Fin (n - 1) × Bool)).card = B2.card := by
      refine card_bij (fun t _ ↦ bend t) (fun t _ ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_) fun E hE ↦ ?_
      · set c0 : ℕ := t.1.1 + 1
        set r1 : Fin n := if t.2.2 then ⟨t.2.1.1, by omega⟩ else ⟨t.2.1.1 + 1, by omega⟩
        set r2 : Fin n := if t.2.2 then ⟨t.2.1.1 + 1, by omega⟩ else ⟨t.2.1.1, by omega⟩
        have hr_ne : r1 ≠ r2 := by cases hb : t.2.2 <;> simp [r1, r2, hb, Fin.ext_iff]
        have hdisj : Disjoint
            ((univ.filter fun c : Fin m ↦ (c : ℕ) ≤ c0).image fun c ↦ (r1, c))
            ((univ.filter fun c : Fin m ↦ c0 ≤ (c : ℕ)).image fun c ↦ (r2, c)) :=
          disjoint_left.mpr fun p h1 h2 ↦ by
            rcases mem_image.mp h1 with ⟨_, _, ha⟩; rcases mem_image.mp h2 with ⟨_, _, hb⟩
            exact hr_ne ((Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm)
        have hcard : (bend t).card = m + 1 := by
          dsimp only [bend]
          rw [card_union_of_disjoint hdisj,
            card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
            card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
          have hc_le : (univ.filter fun c : Fin m ↦ (c : ℕ) ≤ c0).card = c0 + 1 := by
            refine (card_bij (fun (k : Fin (c0 + 1)) _ ↦ (⟨k.1, by omega⟩ : Fin m))
              (fun k _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              fun c hc ↦ ⟨⟨c.1, by have h0 := (mem_filter.mp hc).2; omega⟩, mem_univ _,
                rfl⟩).symm.trans (card_fin _)
          have hc_ge : (univ.filter fun c : Fin m ↦ c0 ≤ (c : ℕ)).card = m - c0 := by
            refine (card_bij (fun (k : Fin (m - c0)) _ ↦ (⟨c0 + k.1, by omega⟩ : Fin m))
              (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by have h0 := congrArg Fin.val h; dsimp at h0; omega))
              fun c hc ↦ ⟨⟨c.1 - c0, by have h0 := (mem_filter.mp hc).2; omega⟩, mem_univ _,
                Fin.ext (by have h0 := (mem_filter.mp hc).2; dsimp; omega)⟩).symm.trans
              (card_fin _)
          rw [hc_le, hc_ge]; omega
        have hblk : vonNeumannBlocksLR n m (bend t) := by
          have hl : ∀ (k : ℕ) (hk : k ≤ c0),
              ((vonNeumannGridGraph n m).induce ((bend t : Finset _) : Set _)).Reachable
                ⟨(r1, ⟨0, by omega⟩), (hmem_bend t _).mpr (Or.inl ⟨rfl, by dsimp; omega⟩)⟩
                ⟨(r1, ⟨k, by omega⟩), (hmem_bend t _).mpr (Or.inl ⟨rfl, hk⟩)⟩ := by
            intro k; induction k with
            | zero => intro _; exact .refl _
            | succ k ih =>
              intro hk; refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
              change |(r1 : ℤ) - (r1 : ℤ)| + |(k : ℤ) - ((k + 1 : ℕ) : ℤ)| = 1
              rw [sub_self, abs_zero, zero_add,
                show (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 by push_cast; ring]
              norm_num
          have hmid : ((vonNeumannGridGraph n m).induce ((bend t : Finset _) : Set _)).Adj
              ⟨(r1, ⟨c0, by omega⟩), (hmem_bend t _).mpr (Or.inl ⟨rfl, le_rfl⟩)⟩
              ⟨(r2, ⟨c0, by omega⟩), (hmem_bend t _).mpr (Or.inr ⟨rfl, le_rfl⟩)⟩ := by
            change |(r1 : ℤ) - (r2 : ℤ)| + |(c0 : ℤ) - (c0 : ℤ)| = 1
            rw [sub_self, abs_zero, add_zero]
            cases hb : t.2.2 <;> simp only [r1, r2, hb, Bool.false_eq_true, ↓reduceIte] <;>
              push_cast <;> ring_nf <;> norm_num
          have hr : ∀ (d : ℕ) (hd : c0 + d < m),
              ((vonNeumannGridGraph n m).induce ((bend t : Finset _) : Set _)).Reachable
                ⟨(r2, ⟨c0, by omega⟩), (hmem_bend t _).mpr (Or.inr ⟨rfl, le_rfl⟩)⟩
                ⟨(r2, ⟨c0 + d, hd⟩), (hmem_bend t _).mpr (Or.inr ⟨rfl, by dsimp; omega⟩)⟩ := by
            intro d; induction d with
            | zero => intro _; exact .refl _
            | succ d ih =>
              intro hd; refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
              change |(r2 : ℤ) - (r2 : ℤ)| + |((c0 + d : ℕ) : ℤ) - ((c0 + (d + 1) : ℕ) : ℤ)| = 1
              rw [sub_self, abs_zero, zero_add,
                show ((c0 + d : ℕ) : ℤ) - ((c0 + (d + 1) : ℕ) : ℤ) = -1 by push_cast; ring]
              norm_num
          have hlast := hr (m - 1 - c0) (by omega)
          have hfin : (⟨c0 + (m - 1 - c0), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact ⟨_, ⟨(r2, ⟨c0 + (m - 1 - c0), by omega⟩),
            (hmem_bend t _).mpr (Or.inr ⟨rfl, by dsimp; omega⟩)⟩, rfl,
            by dsimp; omega, (hl c0 le_rfl).trans (hmid.reachable.trans hlast)⟩
        have hnorow : ¬ hasRow (bend t) := by
          rintro ⟨r, hrsub⟩
          have h0 := (hmem_bend t (r, ⟨0, by omega⟩)).mp (hrsub (mem_image_of_mem _ (mem_univ _)))
          have hm1 := (hmem_bend t (r, ⟨m - 1, by omega⟩)).mp
            (hrsub (mem_image_of_mem _ (mem_univ _)))
          dsimp at h0 hm1
          have hr_eq1 : r = r1 := h0.elim And.left fun ⟨_, h⟩ ↦ by omega
          have hr_eq2 : r = r2 := hm1.elim (fun ⟨_, h⟩ ↦ by omega) And.left
          exact hr_ne (hr_eq1.symm.trans hr_eq2)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcard⟩, hblk⟩, hnorow⟩
      · -- Column `t.1.1 + 1` is the UNIQUE column with 2 elements in `bend t`!
        have h2col : ∀ t (c : Fin m),
            (∃ a b : Fin n, a ≠ b ∧ (a, c) ∈ bend t ∧ (b, c) ∈ bend t) ↔
              (c : ℕ) = t.1.1 + 1 := by
          intro t c; constructor
          · rintro ⟨a, b, hab, ha, hb⟩
            have ha' := (hmem_bend t (a, c)).mp ha
            have hb' := (hmem_bend t (b, c)).mp hb
            dsimp at ha' hb'
            rcases ha' with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hb' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
            · exact absurd rfl hab
            · omega
            · omega
            · exact absurd rfl hab
          · intro hceq
            let r1 : Fin n := if t.2.2 then ⟨t.2.1.1, by omega⟩ else ⟨t.2.1.1 + 1, by omega⟩
            let r2 : Fin n := if t.2.2 then ⟨t.2.1.1 + 1, by omega⟩ else ⟨t.2.1.1, by omega⟩
            exact ⟨r1, r2, by cases hb : t.2.2 <;> simp [r1, r2, hb, Fin.ext_iff],
              (hmem_bend t (r1, c)).mpr (Or.inl ⟨rfl, le_of_eq hceq⟩),
              (hmem_bend t (r2, c)).mpr (Or.inr ⟨rfl, le_of_eq hceq.symm⟩)⟩
        have hc_eq : t₁.1 = t₂.1 := by
          have := (h2col t₂ ⟨t₁.1.1 + 1, by omega⟩).mp (by
            simpa [heq] using (h2col t₁ ⟨t₁.1.1 + 1, by omega⟩).mpr rfl)
          exact Fin.ext (by dsimp at this; omega)
        -- Row at col `0` determines `r1`, row at col `m - 1` determines `r2`!
        let r1a : Fin n := if t₁.2.2 then ⟨t₁.2.1.1, by omega⟩ else ⟨t₁.2.1.1 + 1, by omega⟩
        let r2a : Fin n := if t₁.2.2 then ⟨t₁.2.1.1 + 1, by omega⟩ else ⟨t₁.2.1.1, by omega⟩
        have hin0 := (hmem_bend t₂ (r1a, ⟨0, by omega⟩)).mp
          (heq ▸ (hmem_bend t₁ _).mpr (Or.inl ⟨rfl, by dsimp; omega⟩))
        have hinm := (hmem_bend t₂ (r2a, ⟨m - 1, by omega⟩)).mp
          (heq ▸ (hmem_bend t₁ _).mpr (Or.inr ⟨rfl, by dsimp; omega⟩))
        dsimp at hin0 hinm
        rcases t₁ with ⟨k₁, j₁, b₁⟩; rcases t₂ with ⟨k₂, j₂, b₂⟩
        dsimp at hc_eq r1a r2a hin0 hinm; subst hc_eq
        cases b₁ <;> cases b₂ <;> simp [r1a, r2a, Fin.ext_iff] at hin0 hinm ⊢ <;> omega
      · -- Given `E ∈ B2` (`|E| = m + 1`, blocks LR, no full row): every col has ≥ 1 cell, so
        -- EXACTLY one col `c0` has 2 cells `{a, b}` and all other `m - 1` cols have 1 cell!
        rcases mem_filter.mp hE with ⟨hEB, hnorow⟩
        rcases mem_filter.mp hEB with ⟨hEc, hblk⟩
        have hEm1 : E.card = m + 1 := (mem_filter.mp hEc).2
        let colFib (c : Fin m) := E.filter fun p ↦ p.2 = c
        have hsum_fib : ∑ c : Fin m, (colFib c).card = m + 1 := by
          rw [← hEm1]; simp only [colFib, card_filter]; rw [sum_comm]
          simp
        have hfib_pos : ∀ c : Fin m, 1 ≤ (colFib c).card := fun c ↦ by
          rcases (vonNeumannBlocksLR_card_and_min (by omega)).1 E hblk c with ⟨r, hr⟩
          exact card_pos.mpr ⟨(r, c), mem_filter.mpr ⟨hr, rfl⟩⟩
        have hsum_exc : ∑ c : Fin m, ((colFib c).card - 1) = 1 := by
          have : ∑ c : Fin m, (((colFib c).card - 1) + 1) = m + 1 := by
            simpa [sum_congr rfl fun c (_ : c ∈ univ) ↦ _root_.Nat.sub_add_cancel (hfib_pos c)]
              using hsum_fib
          rw [sum_add_distrib, sum_const, card_fin, smul_eq_mul, mul_one] at this; omega
        obtain ⟨c0, hc0_2, hother_1⟩ : ∃ c0 : Fin m, (colFib c0).card = 2 ∧
            ∀ c ≠ c0, (colFib c).card = 1 := by
          obtain ⟨c0, _, hne0⟩ : ∃ c0 ∈ (univ : Finset (Fin m)), (colFib c0).card - 1 ≠ 0 := by
            by_contra hall; push Not at hall; have := sum_eq_zero hall; omega
          have hle1 : (colFib c0).card - 1 ≤ 1 :=
            (single_le_sum (f := fun x : Fin m ↦ (colFib x).card - 1)
              (fun _ _ ↦ by omega) (mem_univ c0)).trans hsum_exc.le
          have heq1 : (colFib c0).card - 1 = 1 := by omega
          refine ⟨c0, by have := hfib_pos c0; omega, fun c hc ↦ ?_⟩
          have : (colFib c).card - 1 = 0 := by
            have hs := add_sum_erase univ (fun x ↦ (colFib x).card - 1) (mem_univ c0)
            rw [hsum_exc, heq1] at hs
            have hz : ∑ x ∈ univ.erase c0, ((colFib x).card - 1) = 0 := by omega
            exact (sum_eq_zero_iff.mp hz) c (mem_erase.mpr ⟨hc, mem_univ c⟩)
          have := hfib_pos c; omega
        -- Any walk step between col `c` and col `c + 1` shares a row; so rows are constant `r1` on
        -- `[0, c0]` (with `(r1, c0) ∈ E`) and constant `r2` on `[c0, m - 1]` (with `(r2, c0) ∈ E`)!
        rcases hblk with ⟨u, v, hu, hv, ⟨w⟩⟩
        have hstep_col : ∀ k : ℕ, (hk : k + 1 < m) →
            ∃ r : Fin n, (r, ⟨k, by omega⟩) ∈ E ∧ (r, ⟨k + 1, hk⟩) ∈ E := by
          intro k hk
          have : ∀ {a b : {z // z ∈ E}} (q : ((vonNeumannGridGraph n m).induce _).Walk a b),
              (a.1.2 : ℕ) ≤ k → k + 1 ≤ (b.1.2 : ℕ) →
              ∃ r : Fin n, (r, ⟨k, by omega⟩) ∈ E ∧ (r, ⟨k + 1, hk⟩) ∈ E := by
            intro a b q; induction q with
            | nil => intro h1 h2; omega
            | @cons s t _ hst _ ih =>
              intro h1 h2
              by_cases htk : (t.1.2 : ℕ) ≤ k
              · exact ih htk h2
              · change |(s.1.1 : ℤ) - (t.1.1 : ℤ)| + |(s.1.2 : ℤ) - (t.1.2 : ℤ)| = 1 at hst
                have hr_nn := abs_nonneg ((s.1.1 : ℤ) - (t.1.1 : ℤ))
                rw [abs_of_nonpos (by omega : (s.1.2 : ℤ) - (t.1.2 : ℤ) ≤ 0)] at hst
                have hsc : (s.1.2 : ℕ) = k := by omega
                have htc : (t.1.2 : ℕ) = k + 1 := by omega
                have hr0 : |(s.1.1 : ℤ) - (t.1.1 : ℤ)| = 0 := by omega
                rw [abs_eq_zero] at hr0
                have hsr : (s.1.1 : ℕ) = (t.1.1 : ℕ) := by omega
                have hse : s.1 = (s.1.1, ⟨k, by omega⟩) := Prod.ext rfl (Fin.ext hsc)
                have hte : t.1 = (s.1.1, ⟨k + 1, hk⟩) :=
                  Prod.ext (Fin.ext hsr.symm) (Fin.ext htc)
                exact ⟨s.1.1, hse ▸ s.2, hte ▸ t.2⟩
          exact this w (by omega) (by omega)
        have huniq_r : ∀ c ≠ c0, ∀ a b : Fin n, (a, c) ∈ E → (b, c) ∈ E → a = b := by
          intro c hc a b ha hb
          obtain ⟨p, hp⟩ := card_eq_one.mp (hother_1 c hc)
          have h1 : (a, c) = p := mem_singleton.mp (hp ▸ mem_filter.mpr ⟨ha, rfl⟩)
          have h2 : (b, c) = p := mem_singleton.mp (hp ▸ mem_filter.mpr ⟨hb, rfl⟩)
          exact (Prod.mk.inj (h1.trans h2.symm)).1
        -- `c0` cannot be `0` or `m - 1`, else `E` contains a full row!
        have hc0_pos : 0 < (c0 : ℕ) := by
          by_contra hz
          have hc00 : (c0 : ℕ) = 0 := by omega
          rcases hstep_col 0 (by omega) with ⟨r, hr0, hr1⟩
          apply hnorow; refine ⟨r, fun p hp ↦ ?_⟩
          rcases mem_image.mp hp with ⟨c, _, rfl⟩
          have : ∀ (k : ℕ) (hk : k < m), (r, ⟨k, hk⟩) ∈ E := by
            intro k; induction k with
            | zero => exact fun _ ↦ hr0
            | succ k ih =>
              intro hk
              rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkp
              · exact hr1
              · rcases hstep_col k hk with ⟨r', hr'k, hr's⟩
                have heqr : r' = r := huniq_r ⟨k, by omega⟩
                  (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) r' r hr'k (ih _)
                exact heqr ▸ hr's
          exact this c.1 c.2
        have hc0_lt : (c0 : ℕ) + 1 < m := by
          by_contra hge
          have hc0m : (c0 : ℕ) = m - 1 := by have := c0.2; omega
          rcases hstep_col (m - 2) (by omega) with ⟨r, hrm2, hrm1⟩
          apply hnorow; refine ⟨r, fun p hp ↦ ?_⟩
          rcases mem_image.mp hp with ⟨c, _, rfl⟩
          have : ∀ (d : ℕ) (hd : d ≤ m - 1), (r, ⟨m - 1 - d, by omega⟩) ∈ E := by
            intro d; induction d with
            | zero =>
              exact fun _ ↦ by
                have hf : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1 - 0, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                exact hf ▸ hrm1
            | succ d ih =>
              intro hd
              rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdp
              · simpa [show m - 1 - 1 = m - 2 by omega] using hrm2
              · rcases hstep_col (m - 1 - (d + 1)) (by omega) with ⟨r', hr'a, hr'b⟩
                have hfin : (⟨m - 1 - (d + 1) + 1, by omega⟩ : Fin m) = ⟨m - 1 - d, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfin] at hr'b
                have heqr : r' = r := huniq_r ⟨m - 1 - d, by omega⟩
                  (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) r' r hr'b
                  (ih (by omega))
                exact heqr ▸ hr'a
          simpa [show m - 1 - (m - 1 - (c : ℕ)) = (c : ℕ) by omega] using
            this (m - 1 - (c : ℕ)) (by omega)
        -- Now `1 ≤ c0 ≤ m - 2`! Let `r1` be the row on `[0, c0]` and `r2` the row on `[c0, m - 1]`!
        rcases hstep_col ((c0 : ℕ) - 1) (by omega) with ⟨r1, hr1_prev, hr1_c0'⟩
        have hr1_c0 : (r1, c0) ∈ E := by
          have hf : (⟨(c0 : ℕ) - 1 + 1, by omega⟩ : Fin m) = c0 := Fin.ext (by dsimp; omega)
          exact hf ▸ hr1_c0'
        rcases hstep_col (c0 : ℕ) hc0_lt with ⟨r2, hr2_c0, hr2_next⟩
        have hleft : ∀ (k : ℕ) (hk : k ≤ (c0 : ℕ)), (r1, ⟨k, by omega⟩) ∈ E := by
          intro k hk
          obtain ⟨d, hd⟩ : ∃ d, k = (c0 : ℕ) - d := ⟨(c0 : ℕ) - k, by omega⟩
          subst hd
          induction d with
          | zero => exact hr1_c0
          | succ d ih =>
            rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdp
            · exact hr1_prev
            · by_cases hbig : (c0 : ℕ) ≤ d
              · have : (c0 : ℕ) - (d + 1) = (c0 : ℕ) - d := by omega
                simpa [this] using ih (by omega)
              · rcases hstep_col ((c0 : ℕ) - (d + 1)) (by omega) with ⟨r', ha, hb⟩
                have hf : (⟨(c0 : ℕ) - (d + 1) + 1, by omega⟩ : Fin m) = ⟨(c0 : ℕ) - d, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hf] at hb
                have heqr : r' = r1 := huniq_r ⟨(c0 : ℕ) - d, by omega⟩
                  (fun h ↦ by have h0 := congrArg Fin.val h; dsimp at h0; omega)
                  r' r1 hb (ih (by omega))
                exact heqr ▸ ha
        have hright : ∀ (d : ℕ) (hd : (c0 : ℕ) + d < m), (r2, ⟨(c0 : ℕ) + d, hd⟩) ∈ E := by
          intro d; induction d with
          | zero => exact fun _ ↦ hr2_c0
          | succ d ih =>
            intro hd
            rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdp
            · exact hr2_next
            · rcases hstep_col ((c0 : ℕ) + d) (by omega) with ⟨r', ha, hb⟩
              have heqr : r' = r2 := huniq_r ⟨(c0 : ℕ) + d, by omega⟩
                (fun h ↦ by have h0 := congrArg Fin.val h; dsimp at h0; omega)
                r' r2 ha (ih (by omega))
              exact heqr ▸ hb
        have hr12_ne : r1 ≠ r2 := fun heq ↦ hnorow ⟨r1, fun p hp ↦ by
          rcases mem_image.mp hp with ⟨c, _, rfl⟩
          by_cases hle : (c : ℕ) ≤ (c0 : ℕ)
          · exact hleft c.1 hle
          · have hr := hright ((c : ℕ) - (c0 : ℕ)) (by omega)
            have hce : (⟨(c0 : ℕ) + ((c : ℕ) - (c0 : ℕ)), by omega⟩ : Fin m) = c :=
              Fin.ext (by dsimp; omega)
            rw [← heq, hce] at hr; exact hr⟩
        -- Since `colFib c0 = {(r1, c0), (r2, c0)}` and `E` connects col `0` to col `m - 1`,
        -- `(r1, c0)` and `(r2, c0)` must be adjacent (`|r1 - r2| = 1`)!
        let Sleft := (univ.filter fun c : Fin m ↦ (c : ℕ) ≤ (c0 : ℕ)).image fun c ↦ (r1, c)
        let Sright := (univ.filter fun c : Fin m ↦ (c0 : ℕ) ≤ (c : ℕ)).image fun c ↦ (r2, c)
        have hE_eq : Sleft ∪ Sright = E := by
          refine eq_of_subset_of_card_le (union_subset
            (fun p hp ↦ by
              rcases mem_image.mp hp with ⟨c, hc, rfl⟩
              exact hleft c.1 (mem_filter.mp hc).2)
            (fun p hp ↦ by
              rcases mem_image.mp hp with ⟨c, hc, rfl⟩
              have hge := (mem_filter.mp hc).2
              have hr := hright ((c : ℕ) - (c0 : ℕ)) (by omega)
              have hce : (⟨(c0 : ℕ) + ((c : ℕ) - (c0 : ℕ)), by omega⟩ : Fin m) = c :=
                Fin.ext (by dsimp; omega)
              rwa [hce] at hr)) ?_
          have hd : Disjoint Sleft Sright := disjoint_left.mpr fun p h1 h2 ↦ by
            rcases mem_image.mp h1 with ⟨_, _, ha⟩; rcases mem_image.mp h2 with ⟨_, _, hb⟩
            exact hr12_ne ((Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm)
          rw [hEm1, card_union_of_disjoint hd,
            card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
            card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
          have h1 : (univ.filter fun c : Fin m ↦ (c : ℕ) ≤ (c0 : ℕ)).card = (c0 : ℕ) + 1 :=
            (card_bij (fun (k : Fin ((c0 : ℕ) + 1)) _ ↦ (⟨k.1, by omega⟩ : Fin m))
              (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              fun c hc ↦ ⟨⟨c.1, by have h0 := (mem_filter.mp hc).2; omega⟩, mem_univ _,
                rfl⟩).symm.trans (card_fin _)
          have h2 : (univ.filter fun c : Fin m ↦ (c0 : ℕ) ≤ (c : ℕ)).card = m - (c0 : ℕ) :=
            (card_bij (fun (k : Fin (m - (c0 : ℕ))) _ ↦ (⟨(c0 : ℕ) + k.1, by omega⟩ : Fin m))
              (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              fun c hc ↦ ⟨⟨c.1 - (c0 : ℕ), by have := (mem_filter.mp hc).2; omega⟩, mem_univ _,
                Fin.ext (by have := (mem_filter.mp hc).2; dsimp; omega)⟩).symm.trans (card_fin _)
          rw [h1, h2]; omega
        have hr_adj : |(r1 : ℤ) - (r2 : ℤ)| = 1 := by
          by_contra hna
          have hstay : ∀ {a b : {z // z ∈ E}} (q : ((vonNeumannGridGraph n m).induce _).Walk a b),
              a.1 ∈ Sleft → b.1 ∈ Sleft := by
            intro a b q; induction q with
            | nil => exact id
            | @cons s t _ hst _ ih =>
              intro hs; apply ih
              have htu : t.1 ∈ Sleft ∪ Sright := by rw [hE_eq]; exact t.2
              rcases mem_union.mp htu with htl | htr
              · exact htl
              · exfalso
                rcases mem_image.mp hs with ⟨_, _, hsa⟩
                rcases mem_image.mp htr with ⟨_, _, hta⟩
                change |(s.1.1 : ℤ) - (t.1.1 : ℤ)| + |(s.1.2 : ℤ) - (t.1.2 : ℤ)| = 1 at hst
                rw [← (Prod.mk.inj hsa).1, ← (Prod.mk.inj hta).1] at hst
                have hc_nn := abs_nonneg ((s.1.2 : ℤ) - (t.1.2 : ℤ))
                have hr_pos : 0 < |(r1 : ℤ) - (r2 : ℤ)| :=
                  abs_pos.mpr (sub_ne_zero.mpr fun h ↦
                    hr12_ne (Fin.ext (Int.ofNat.inj h)))
                exact hna (by omega)
          have huL : u.1 ∈ Sleft := by
            have huu : u.1 ∈ Sleft ∪ Sright := by rw [hE_eq]; exact u.2
            rcases mem_union.mp huu with h | h
            · exact h
            · rcases mem_image.mp h with ⟨c, hc, hcu⟩
              have hge := (mem_filter.mp hc).2
              have huc : (c : ℕ) = 0 := by rw [(Prod.mk.inj hcu).2, hu]
              omega
          have hvL := hstay w huL
          rcases mem_image.mp hvL with ⟨c, hc, hcv⟩
          have hle := (mem_filter.mp hc).2
          have hvc : (c : ℕ) = m - 1 := by rw [(Prod.mk.inj hcv).2, hv]
          omega
        let fk : Fin (m - 2) := ⟨(c0 : ℕ) - 1, by omega⟩
        have hfk : fk.1 + 1 = (c0 : ℕ) := by dsimp [fk]; omega
        have hr_cases : (r2 : ℕ) = (r1 : ℕ) + 1 ∨ (r1 : ℕ) = (r2 : ℕ) + 1 := by
          rcases abs_cases ((r1 : ℤ) - (r2 : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        rcases hr_cases with hup | hdn
        · refine ⟨(fk, ⟨r1.1, by omega⟩, true), mem_univ _, ?_⟩
          dsimp only [bend]; simp only [hfk, ↓reduceIte,
            show (⟨r1.1 + 1, by omega⟩ : Fin n) = r2 from Fin.ext hup.symm]
          exact hE_eq
        · refine ⟨(fk, ⟨r2.1, by omega⟩, false), mem_univ _, ?_⟩
          dsimp only [bend]; simp only [hfk, Bool.false_eq_true, ↓reduceIte,
            show (⟨r2.1 + 1, by omega⟩ : Fin n) = r1 from Fin.ext hdn.symm]
          exact hE_eq
    rw [← hbij, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool]
    ring
  rw [hpart, hB1, hB2]

private lemma vnAdj_iff_nat {n m : ℕ} {p q : Fin n × Fin m} :
    (vonNeumannGridGraph n m).Adj p q ↔
      ((p.1 : ℕ) = (q.1 : ℕ) ∧ ((q.2 : ℕ) = (p.2 : ℕ) + 1 ∨ (p.2 : ℕ) = (q.2 : ℕ) + 1)) ∨
      ((p.2 : ℕ) = (q.2 : ℕ) ∧ ((q.1 : ℕ) = (p.1 : ℕ) + 1 ∨ (p.1 : ℕ) = (q.1 : ℕ) + 1)) := by
  change |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1 ↔ _
  rcases abs_cases ((p.1 : ℤ) - (q.1 : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases ((p.2 : ℤ) - (q.2 : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma not_induce_walk_of_cut {n m : ℕ} {E A : Finset (Fin n × Fin m)}
    (hcut : ∀ a ∈ A, ∀ b ∈ E, b ∉ A → ¬ (vonNeumannGridGraph n m).Adj a b)
    {u v : {z // z ∈ E}} (w : ((vonNeumannGridGraph n m).induce (E : Set _)).Walk u v)
    (hu : u.1 ∈ A) : v.1 ∈ A := by
  induction w with
  | nil => exact hu
  | @cons s t _ hst _ ih => exact ih (by_contra fun ht ↦ hcut s.1 hu t.1 t.2 ht hst)

private def strip3FullRow {n : ℕ} (r : Fin n) : Finset (Fin n × Fin 3) :=
  {(r, 0), (r, 1), (r, 2)}

private def strip3SBend {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 1)) (b : Bool) :
    Finset (Fin n × Fin 3) :=
  let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
  let r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
  {(r1, 0), (r1, 1), (r2, 1), (r2, 2)}

/-- Count the full-row and S-bend `(m + 2)`-blocking families in `(n, 3)` (`d = 5`). -/
private lemma card_blocking_strip3_5_c12 {n : ℕ} (hn : 2 ≤ n) :
    ((blockingStates n 3 5).filter fun E ↦ ∃ r, strip3FullRow r ⊆ E).card =
        n * (3 * n - 3).choose 2 ∧
      ((blockingStates n 3 5).filter fun E ↦
        (¬ ∃ r, strip3FullRow r ⊆ E) ∧ ∃ r b, strip3SBend hn r b ⊆ E).card =
        6 * (n - 1) * (n - 2) := by
  classical
  have hblk_eq :
      blockingStates n 3 5 = (statesOfCard n 3 5).filter (vonNeumannBlocksLR n 3) := by
    ext E; simp
  rw [hblk_eq]
  let fullRow (r : Fin n) : Finset (Fin n × Fin 3) := {(r, 0), (r, 1), (r, 2)}
  let sBend (r : Fin (n - 1)) (b : Bool) : Finset (Fin n × Fin 3) :=
    let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
    let r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
    {(r1, 0), (r1, 1), (r2, 1), (r2, 2)}
  have hrow_card : ∀ r, (fullRow r).card = 3 := fun r ↦ by
    dsimp only [fullRow]
    rw [card_insert_of_notMem (by simp [Prod.ext_iff]), card_pair (by simp [Prod.ext_iff])]
  let hasRow (E : Finset (Fin n × Fin 3)) : Prop := ∃ r, fullRow r ⊆ E
  let hasSB (E : Finset (Fin n × Fin 3)) : Prop := ∃ r b, sBend r b ⊆ E
  let B := (statesOfCard n 3 5).filter (vonNeumannBlocksLR n 3)
  let C1 := B.filter hasRow
  let C2 := B.filter fun E ↦ ¬ hasRow E ∧ hasSB E
  change C1.card = n * (3 * n - 3).choose 2 ∧ C2.card = 6 * (n - 1) * (n - 2)
  -- `C1`: unique full row `r` (since `5 < 6 = 3 + 3`) + 2-subset of `univ \ fullRow r` (`3n - 3`
  -- cells)
  have hC1 : C1.card = n * (3 * n - 3).choose 2 := by
    let idx := (univ : Finset (Fin n)).sigma fun r ↦ (univ \ fullRow r).powersetCard 2
    refine (card_bij (s := idx) (fun p _ ↦ fullRow p.1 ∪ p.2) (fun p hp ↦ ?_)
      (fun p₁ h₁ p₂ h₂ heq ↦ ?_) fun E hE ↦ ?_).symm.trans (by
      dsimp only [idx]; rw [card_sigma]
      have hf : ∀ r : Fin n, ((univ \ fullRow r).powersetCard 2).card = (3 * n - 3).choose 2 :=
        fun r ↦ by rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hrow_card, mul_comm]
      rw [sum_congr rfl fun r _ ↦ hf r, sum_const, card_fin, smul_eq_mul])
    · rcases mem_powersetCard.mp (mem_sigma.mp hp).2 with ⟨hsub, hc2⟩
      have hd : Disjoint (fullRow p.1) p.2 :=
        disjoint_left.mpr fun x a b ↦ (mem_sdiff.mp (hsub b)).2 a
      have a1 : ((vonNeumannGridGraph n 3).induce ((fullRow p.1 ∪ p.2 : Finset _) : Set _)).Adj
          ⟨(p.1, 0), mem_union_left _ (by simp [fullRow])⟩
          ⟨(p.1, 1), mem_union_left _ (by simp [fullRow])⟩ := by
        change |(p.1 : ℤ) - (p.1 : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
      have a2 : ((vonNeumannGridGraph n 3).induce ((fullRow p.1 ∪ p.2 : Finset _) : Set _)).Adj
          ⟨(p.1, 1), mem_union_left _ (by simp [fullRow])⟩
          ⟨(p.1, 2), mem_union_left _ (by simp [fullRow])⟩ := by
        change |(p.1 : ℤ) - (p.1 : ℤ)| + |(1 : ℤ) - 2| = 1; norm_num
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        by rw [card_union_of_disjoint hd, hrow_card, hc2]⟩,
        ⟨_, _, rfl, rfl, a1.reachable.trans a2.reachable⟩⟩, p.1, subset_union_left⟩
    · have hr : p₁.1 = p₂.1 := by
        by_contra hne
        have hd : Disjoint (fullRow p₁.1) (fullRow p₂.1) := disjoint_left.mpr fun x a b ↦ by
          simp only [fullRow, mem_insert, mem_singleton] at a b
          rcases a with rfl | rfl | rfl <;> rcases b with h | h | h <;> exact hne (Prod.mk.inj h).1
        have hc := card_le_card (union_subset (subset_union_left (s₂ := p₁.2))
          (heq ▸ subset_union_left (s₂ := p₂.2)))
        rw [card_union_of_disjoint hd, hrow_card, hrow_card] at hc
        have hc5 : (fullRow p₁.1 ∪ p₁.2).card ≤ 5 := (card_union_le _ _).trans
          (by rw [hrow_card, (mem_powersetCard.mp (mem_sigma.mp h₁).2).2])
        omega
      rcases p₁ with ⟨r₁, T₁⟩; rcases p₂ with ⟨r₂, T₂⟩; dsimp at hr heq; subst hr
      congr 1
      have hd1 := (mem_powersetCard.mp (mem_sigma.mp h₁).2).1
      have hd2 := (mem_powersetCard.mp (mem_sigma.mp h₂).2).1
      ext x; constructor <;> intro hx
      · rcases mem_union.mp (heq ▸ mem_union_right _ hx) with h | h
        · exact absurd h (mem_sdiff.mp (hd1 hx)).2
        · exact h
      · rcases mem_union.mp (heq.symm ▸ mem_union_right _ hx) with h | h
        · exact absurd h (mem_sdiff.mp (hd2 hx)).2
        · exact h
    · rcases mem_filter.mp hE with ⟨hEB, r, hrsub⟩
      refine ⟨⟨r, E \ fullRow r⟩, mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr
        ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
         by rw [card_sdiff_of_subset hrsub, (mem_filter.mp (mem_filter.mp hEB).1).2, hrow_card]⟩⟩,
        union_sdiff_of_subset hrsub⟩
  -- `C2`: unique `(r, b)` + 1 cell outside the `2 × 3` rectangle `{r, r+1} × Fin 3` (`3n - 6 = 3(n
  -- - 2)` choices!)
  have hC2 : C2.card = 6 * (n - 1) * (n - 2) := by
    let idx := (univ : Finset (Fin (n - 1) × Bool)).sigma fun rb ↦
      (univ : Finset (Fin n × Fin 3)).filter fun x ↦ (x.1 : ℕ) ≠ rb.1.1 ∧ (x.1 : ℕ) ≠ rb.1.1 + 1
    refine (card_bij (s := idx) (fun p _ ↦ insert p.2 (sBend p.1.1 p.1.2)) (fun p hp ↦ ?_)
      (fun p₁ h₁ p₂ h₂ heq ↦ ?_) fun E hE ↦ ?_).symm.trans (by
      dsimp only [idx]; rw [card_sigma]
      have hf : ∀ rb : Fin (n - 1) × Bool,
          ((univ : Finset (Fin n × Fin 3)).filter fun x ↦
            (x.1 : ℕ) ≠ rb.1.1 ∧ (x.1 : ℕ) ≠ rb.1.1 + 1).card = 3 * (n - 2) := fun rb ↦ by
        let rect : Finset (Fin n × Fin 3) :=
          fullRow ⟨rb.1.1, by omega⟩ ∪ fullRow ⟨rb.1.1 + 1, by omega⟩
        have heq_s : ((univ : Finset (Fin n × Fin 3)).filter fun x ↦
            (x.1 : ℕ) ≠ rb.1.1 ∧ (x.1 : ℕ) ≠ rb.1.1 + 1) = univ \ rect := by
          ext ⟨xr, xc⟩; simp only [mem_filter, mem_univ, true_and, mem_sdiff, rect, fullRow,
            mem_union, mem_insert, mem_singleton, Prod.mk.injEq, Fin.ext_iff]
          fin_cases xc <;> simp
        have hd : Disjoint (fullRow ⟨rb.1.1, by omega⟩) (fullRow ⟨rb.1.1 + 1, by omega⟩) := by
          rw [disjoint_left]; intro x a b
          simp only [fullRow, mem_insert, mem_singleton] at a b
          rcases a with rfl | rfl | rfl <;> rcases b with h | h | h <;>
            have := congrArg (fun q : Fin n × Fin 3 ↦ (q.1 : ℕ)) h <;> dsimp at this <;> omega
        rw [heq_s, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, card_union_of_disjoint hd, hrow_card, hrow_card]
        omega
      rw [sum_congr rfl fun rb _ ↦ hf rb, sum_const, card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
      ring)
    · rcases mem_filter.mp (mem_sigma.mp hp).2 with ⟨_, hxr1, hxr2⟩
      set r := p.1.1; set b := p.1.2; set x := p.2
      have hx_not : x ∉ sBend r b := by
        cases b <;> simp only [sBend, mem_insert, mem_singleton] <;>
          rintro (h | h | h | h) <;>
          have := congrArg (fun q : Fin n × Fin 3 ↦ (q.1 : ℕ)) h <;> dsimp at this <;> omega
      have hsb4 : (sBend r b).card = 4 := by
        cases b <;> simp only [sBend]
        all_goals
          rw [card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
            card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
            card_pair (by simp [Prod.ext_iff, Fin.ext_iff])]
      have hblk : vonNeumannBlocksLR n 3 (insert x (sBend r b)) := by
        set r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
        set r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
        set IS := insert x (sBend r b)
        have m1 : (r1, (0 : Fin 3)) ∈ IS := mem_insert_of_mem (by simp [sBend, r1])
        have m2 : (r1, (1 : Fin 3)) ∈ IS := mem_insert_of_mem (by simp [sBend, r1])
        have m3 : (r2, (1 : Fin 3)) ∈ IS := mem_insert_of_mem (by simp [sBend, r2])
        have m4 : (r2, (2 : Fin 3)) ∈ IS := mem_insert_of_mem (by simp [sBend, r2])
        have a1 : ((vonNeumannGridGraph n 3).induce (IS : Set _)).Adj ⟨(r1, 0), m1⟩ ⟨(r1, 1),
          m2⟩ := by
          change |(r1 : ℤ) - (r1 : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
        have a2 : ((vonNeumannGridGraph n 3).induce (IS : Set _)).Adj ⟨(r1, 1), m2⟩ ⟨(r2, 1),
          m3⟩ := by
          change |(r1 : ℤ) - (r2 : ℤ)| + |(1 : ℤ) - 1| = 1
          rw [sub_self, abs_zero, add_zero]
          cases hb : b <;> simp only [r1, r2, hb, Bool.false_eq_true, ↓reduceIte] <;>
            push_cast <;> ring_nf <;> norm_num
        have a3 : ((vonNeumannGridGraph n 3).induce (IS : Set _)).Adj ⟨(r2, 1), m3⟩ ⟨(r2, 2),
          m4⟩ := by
          change |(r2 : ℤ) - (r2 : ℤ)| + |(1 : ℤ) - 2| = 1; norm_num
        exact ⟨_, _, rfl, rfl, a1.reachable.trans (a2.reachable.trans a3.reachable)⟩
      have hnorow : ¬ hasRow (insert x (sBend r b)) := by
        rintro ⟨q, hq⟩
        have h0 := mem_insert.mp (hq (by simp [fullRow] : (q, 0) ∈ fullRow q))
        have h2 := mem_insert.mp (hq (by simp [fullRow] : (q, 2) ∈ fullRow q))
        have hqr : ∀ {c : Fin 3}, (q, c) = x → (q : ℕ) ≠ r.1 ∧ (q : ℕ) ≠ r.1 + 1 := fun h ↦ by
          have hqx : (q : ℕ) = (x.1 : ℕ) := congrArg (fun z : Fin n × Fin 3 ↦ (z.1 : ℕ)) h
          exact ⟨fun a ↦ hxr1 (hqx ▸ a), fun a ↦ hxr2 (hqx ▸ a)⟩
        have hsb02 : ∀ {c : Fin 3}, c = 0 → (q, c) ∈ sBend r b →
            (q : ℕ) = if b then r.1 else r.1 + 1 := fun hc hm ↦ by
          subst hc
          cases hb : b <;>
            simp only [sBend, hb, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
              Prod.mk.injEq] at hm ⊢
          all_goals
            rcases hm with ⟨hqe, _⟩ | ⟨_, hce⟩ | ⟨_, hce⟩ | ⟨_, hce⟩
            · exact congrArg Fin.val hqe
            all_goals exact absurd hce (by decide)
        have hsb20 : ∀ {c : Fin 3}, c = 2 → (q, c) ∈ sBend r b →
            (q : ℕ) = if b then r.1 + 1 else r.1 := fun hc hm ↦ by
          subst hc
          cases hb : b <;>
            simp only [sBend, hb, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
              Prod.mk.injEq] at hm ⊢
          all_goals
            rcases hm with ⟨_, hce⟩ | ⟨_, hce⟩ | ⟨_, hce⟩ | ⟨hqe, _⟩
            any_goals exact absurd hce (by decide)
            · exact congrArg Fin.val hqe
        rcases h0 with h0x | h0s
        · rcases h2 with h2x | h2s
          · have : (0 : Fin 3) = 2 := (Prod.mk.inj (h0x.trans h2x.symm)).2
            exact absurd this (by decide)
          · have hq2 := hsb20 rfl h2s; have hne := hqr h0x
            cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hq2 <;> omega
        · rcases h2 with h2x | h2s
          · have hq0 := hsb02 rfl h0s; have hne := hqr h2x
            cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hq0 <;> omega
          · have hq0 := hsb02 rfl h0s; have hq2 := hsb20 rfl h2s
            cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hq0 hq2 <;> omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        by rw [card_insert_of_notMem hx_not, hsb4]⟩, hblk⟩, hnorow, r, b, subset_insert _ _⟩
    · rcases p₁ with ⟨⟨r₁, b₁⟩, x₁⟩; rcases p₂ with ⟨⟨r₂, b₂⟩, x₂⟩
      rcases mem_filter.mp (mem_sigma.mp h₁).2 with ⟨_, hx1a, hx1b⟩
      rcases mem_filter.mp (mem_sigma.mp h₂).2 with ⟨_, hx2a, hx2b⟩
      dsimp at hx1a hx1b hx2a hx2b heq
      -- In `insert x (sBend r b)`, `(⟨r, _⟩, 1)` and `(⟨r+1, _⟩, 1)` are BOTH members, while `x`
      -- has
      -- row `∉ {r, r+1}`! Check col-1 elements: `{r₁, r₁+1} ⊆ {r₂, r₂+1, x₂.1}` and `{r₂, r₂+1} ⊆
      -- {r₁, r₁+1, x₁.1}`!
      have hcol1_mem : ∀ (r : Fin (n - 1)) (b : Bool),
          ((⟨r.1, by omega⟩ : Fin n), (1 : Fin 3)) ∈ sBend r b ∧
          ((⟨r.1 + 1, by omega⟩ : Fin n), (1 : Fin 3)) ∈ sBend r b := by
        intro r b; cases b <;> simp [sBend]
      have hm1a : ((⟨r₁.1, by omega⟩ : Fin n), (1 : Fin 3)) ∈ insert x₂ (sBend r₂ b₂) :=
        heq ▸ mem_insert_of_mem (hcol1_mem r₁ b₁).1
      have hm1b : ((⟨r₁.1 + 1, by omega⟩ : Fin n), (1 : Fin 3)) ∈ insert x₂ (sBend r₂ b₂) :=
        heq ▸ mem_insert_of_mem (hcol1_mem r₁ b₁).2
      have hm2a : ((⟨r₂.1, by omega⟩ : Fin n), (1 : Fin 3)) ∈ insert x₁ (sBend r₁ b₁) :=
        heq.symm ▸ mem_insert_of_mem (hcol1_mem r₂ b₂).1
      have hm2b : ((⟨r₂.1 + 1, by omega⟩ : Fin n), (1 : Fin 3)) ∈ insert x₁ (sBend r₁ b₁) :=
        heq.symm ▸ mem_insert_of_mem (hcol1_mem r₂ b₂).2
      have hsb_col1 : ∀ (r : Fin (n - 1)) (b : Bool) (y : Fin n),
          (y, (1 : Fin 3)) ∈ sBend r b → (y : ℕ) = r.1 ∨ (y : ℕ) = r.1 + 1 := by
        intro r b y hm
        cases b <;> simp only [sBend, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
          Prod.mk.injEq] at hm
        all_goals
          rcases hm with ⟨_, hc⟩ | ⟨hy, _⟩ | ⟨hy, _⟩ | ⟨_, hc⟩
          · exact absurd hc (by decide)
          · have := congrArg Fin.val hy; dsimp only at this; omega
          · have := congrArg Fin.val hy; dsimp only at this; omega
          · exact absurd hc (by decide)
      have hsb_row : ∀ (r : Fin (n - 1)) (b : Bool) (p : Fin n × Fin 3),
          p ∈ sBend r b → (p.1 : ℕ) = r.1 ∨ (p.1 : ℕ) = r.1 + 1 := by
        intro r b p hm
        cases b <;> simp only [sBend, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton]
          at hm
        all_goals
          rcases hm with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
      have hr_eq : r₁ = r₂ := by
        by_contra hne
        have hval_ne : r₁.1 ≠ r₂.1 := fun h ↦ hne (Fin.ext h)
        have h1a : r₁.1 = (x₂.1 : ℕ) ∧ (x₂.2 : ℕ) = 1 ∨ r₁.1 = r₂.1 + 1 := by
          rcases mem_insert.mp hm1a with h | h
          · exact Or.inl ⟨congrArg (fun p : Fin n × Fin 3 ↦ (p.1 : ℕ)) h,
              (congrArg (fun p : Fin n × Fin 3 ↦ (p.2 : ℕ)) h).symm⟩
          · have := hsb_col1 r₂ b₂ _ h; dsimp only at this; omega
        have h1b : r₁.1 + 1 = (x₂.1 : ℕ) ∧ (x₂.2 : ℕ) = 1 ∨ r₁.1 + 1 = r₂.1 := by
          rcases mem_insert.mp hm1b with h | h
          · exact Or.inl ⟨congrArg (fun p : Fin n × Fin 3 ↦ (p.1 : ℕ)) h,
              (congrArg (fun p : Fin n × Fin 3 ↦ (p.2 : ℕ)) h).symm⟩
          · have := hsb_col1 r₂ b₂ _ h; dsimp only at this; omega
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · obtain ⟨hx2r, hx2c⟩ : r₁.1 = (x₂.1 : ℕ) ∧ (x₂.2 : ℕ) = 1 := by omega
          obtain ⟨ca, hca1, hca_in⟩ :
              ∃ c : Fin 3, c ≠ 1 ∧ ((⟨r₁.1, by omega⟩ : Fin n), c) ∈ sBend r₁ b₁ := by
            cases b₁
            · exact ⟨2, by decide, by simp [sBend]⟩
            · exact ⟨0, by decide, by simp [sBend]⟩
          rcases mem_insert.mp (heq ▸ mem_insert_of_mem hca_in) with h | h
          · exact hca1 ((Prod.mk.inj h).2.trans (Fin.ext hx2c))
          · have := hsb_row r₂ b₂ _ h; dsimp only at this; omega
        · obtain ⟨hx2r, hx2c⟩ : r₁.1 + 1 = (x₂.1 : ℕ) ∧ (x₂.2 : ℕ) = 1 := by omega
          obtain ⟨cb, hcb1, hcb_in⟩ :
              ∃ c : Fin 3, c ≠ 1 ∧ ((⟨r₁.1 + 1, by omega⟩ : Fin n), c) ∈ sBend r₁ b₁ := by
            cases b₁
            · exact ⟨0, by decide, by simp [sBend]⟩
            · exact ⟨2, by decide, by simp [sBend]⟩
          rcases mem_insert.mp (heq ▸ mem_insert_of_mem hcb_in) with h | h
          · exact hcb1 ((Prod.mk.inj h).2.trans (Fin.ext hx2c))
          · have := hsb_row r₂ b₂ _ h; dsimp only at this; omega
      subst hr_eq
      have hb_eq : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          have h0 : ((⟨r₁.1 + 1, by omega⟩ : Fin n), (0 : Fin 3)) ∈ insert x₂ (sBend r₁ true) :=
            heq ▸ mem_insert_of_mem (by simp [sBend])
          rcases mem_insert.mp h0 with h | h
          · exact hx2b (congrArg (fun p : Fin n × Fin 3 ↦ (p.1 : ℕ)) h).symm
          · simp only [sBend, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨hr, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
            · have := congrArg Fin.val hr; dsimp only at this; omega
            all_goals exact absurd hc (by decide)
        · exfalso
          have h0 : ((⟨r₁.1, by omega⟩ : Fin n), (0 : Fin 3)) ∈ insert x₂ (sBend r₁ false) :=
            heq ▸ mem_insert_of_mem (by simp [sBend])
          rcases mem_insert.mp h0 with h | h
          · exact hx2a (congrArg (fun p : Fin n × Fin 3 ↦ (p.1 : ℕ)) h).symm
          · simp only [sBend, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
              Prod.mk.injEq] at h
            rcases h with ⟨hr, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
            · have := congrArg Fin.val hr; dsimp only at this; omega
            all_goals exact absurd hc (by decide)
        · rfl
      subst hb_eq
      have hx_eq : x₁ = x₂ := by
        have hin : x₁ ∈ insert x₂ (sBend r₁ b₁) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hin with rfl | hsb
        · rfl
        · exfalso
          cases b₁ <;> simp only [sBend, Bool.false_eq_true, ↓reduceIte, mem_insert,
            mem_singleton] at hsb <;>
            rcases hsb with h | h | h | h <;>
            have := congrArg (fun p : Fin n × Fin 3 ↦ (p.1 : ℕ)) h <;> dsimp at this <;> omega
      subst hx_eq; rfl
    · rcases mem_filter.mp hE with ⟨hEB, hnorow, r, b, hsub⟩
      have hsb4 : (sBend r b).card = 4 := by
        cases b <;> simp only [sBend]
        all_goals
          rw [card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
            card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
            card_pair (by simp [Prod.ext_iff, Fin.ext_iff])]
      have hd : (E \ sBend r b).card = 1 := by
        rw [card_sdiff_of_subset hsub, (mem_filter.mp (mem_filter.mp hEB).1).2, hsb4]
      obtain ⟨x, hx⟩ := card_eq_one.mp hd
      have hxm := mem_sdiff.mp (hx ▸ mem_singleton_self x)
      have hE_eq : insert x (sBend r b) = E := by
        ext y; simp only [mem_insert]
        exact ⟨fun h ↦ by
            rcases h with rfl | hy
            · exact hxm.1
            · exact hsub hy,
          fun hy ↦ if hyb : y ∈ sBend r b then Or.inr hyb
            else Or.inl (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hy, hyb⟩))⟩
      -- Since `x ∉ sBend r b` and `¬ hasRow E`, `x` cannot be in `{r, r+1} × Fin 3`!
      have hx_out : (x.1 : ℕ) ≠ r.1 ∧ (x.1 : ℕ) ≠ r.1 + 1 := by
        rcases x with ⟨xr, xc⟩
        have hnot := hxm.2
        cases b
        · refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
          · have hxr : xr = ⟨r.1, by omega⟩ := Fin.ext h0
            rw [hxr] at hE_eq hnot
            fin_cases xc
            · exact hnorow ⟨⟨r.1, by omega⟩, fun z hz ↦ by
                rw [← hE_eq]; simp only [fullRow, sBend, mem_insert, mem_singleton] at hz ⊢; tauto⟩
            · exact hnot (by simp [sBend])
            · exact hnot (by simp [sBend])
          · have hxr : xr = ⟨r.1 + 1, by omega⟩ := Fin.ext h1
            rw [hxr] at hE_eq hnot
            fin_cases xc
            · exact hnot (by simp [sBend])
            · exact hnot (by simp [sBend])
            · exact hnorow ⟨⟨r.1 + 1, by omega⟩, fun z hz ↦ by
                rw [← hE_eq]; simp only [fullRow, sBend, mem_insert, mem_singleton] at hz ⊢; tauto⟩
        · refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
          · have hxr : xr = ⟨r.1, by omega⟩ := Fin.ext h0
            rw [hxr] at hE_eq hnot
            fin_cases xc
            · exact hnot (by simp [sBend])
            · exact hnot (by simp [sBend])
            · exact hnorow ⟨⟨r.1, by omega⟩, fun z hz ↦ by
                rw [← hE_eq]; simp only [fullRow, sBend, mem_insert, mem_singleton] at hz ⊢; tauto⟩
          · have hxr : xr = ⟨r.1 + 1, by omega⟩ := Fin.ext h1
            rw [hxr] at hE_eq hnot
            fin_cases xc
            · exact hnorow ⟨⟨r.1 + 1, by omega⟩, fun z hz ↦ by
                rw [← hE_eq]; simp only [fullRow, sBend, mem_insert, mem_singleton] at hz ⊢; tauto⟩
            · exact hnot (by simp [sBend])
            · exact hnot (by simp [sBend])
      exact ⟨⟨(r, b), x⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx_out⟩⟩, hE_eq⟩
  exact ⟨hC1, hC2⟩

private lemma card_blocking_strip3_5_c3 {n : ℕ} (hn : 2 ≤ n) :
    ((blockingStates n 3 5).filter fun E ↦
      (¬ ∃ r, strip3FullRow r ⊆ E) ∧ ¬ ∃ r b, strip3SBend hn r b ⊆ E).card = 2 * (n - 2) := by
  classical
  have hblk_eq :
      blockingStates n 3 5 = (statesOfCard n 3 5).filter (vonNeumannBlocksLR n 3) := by
    ext E; simp
  rw [hblk_eq]
  let fullRow (r : Fin n) : Finset (Fin n × Fin 3) := {(r, 0), (r, 1), (r, 2)}
  let sBend (r : Fin (n - 1)) (b : Bool) : Finset (Fin n × Fin 3) :=
    let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
    let r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
    {(r1, 0), (r1, 1), (r2, 1), (r2, 2)}
  let hasRow (E : Finset (Fin n × Fin 3)) : Prop := ∃ r, fullRow r ⊆ E
  let hasSB (E : Finset (Fin n × Fin 3)) : Prop := ∃ r b, sBend r b ⊆ E
  change (((statesOfCard n 3 5).filter (vonNeumannBlocksLR n 3)).filter
    fun E ↦ ¬ hasRow E ∧ ¬ hasSB E).card = 2 * (n - 2)
  let longBend (r : Fin (n - 2)) (b : Bool) : Finset (Fin n × Fin 3) :=
    let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 2, by omega⟩
    let rm : Fin n := ⟨r.1 + 1, by omega⟩
    let r2 : Fin n := if b then ⟨r.1 + 2, by omega⟩ else ⟨r.1, by omega⟩
    {(r1, 0), (r1, 1), (rm, 1), (r2, 1), (r2, 2)}
  refine (card_bij (fun (p : Fin (n - 2) × Bool) _ ↦ longBend p.1 p.2) (fun p _ ↦ ?_)
    (fun p₁ _ p₂ _ heq ↦ ?_) fun E hE ↦ ?_).symm.trans
    (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm])
  · rcases p with ⟨r, b⟩
    have hcard5 : (longBend r b).card = 5 := by
      cases b <;> simp only [longBend]
      all_goals
        rw [card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
          card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
          card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
          card_pair (by simp [Prod.ext_iff, Fin.ext_iff])]
    set r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 2, by omega⟩
    set rm : Fin n := ⟨r.1 + 1, by omega⟩
    set r2 : Fin n := if b then ⟨r.1 + 2, by omega⟩ else ⟨r.1, by omega⟩
    have hblk : vonNeumannBlocksLR n 3 (longBend r b) := by
      set LB := longBend r b
      have m1 : (r1, (0 : Fin 3)) ∈ LB := by dsimp [LB, longBend]; simp [r1]
      have m2 : (r1, (1 : Fin 3)) ∈ LB := by dsimp [LB, longBend]; simp [r1]
      have m3 : (rm, (1 : Fin 3)) ∈ LB := by dsimp [LB, longBend]; simp [rm]
      have m4 : (r2, (1 : Fin 3)) ∈ LB := by dsimp [LB, longBend]; simp [r2]
      have m5 : (r2, (2 : Fin 3)) ∈ LB := by dsimp [LB, longBend]; simp [r2]
      have a1 : ((vonNeumannGridGraph n 3).induce (LB : Set _)).Adj ⟨(r1, 0), m1⟩ ⟨(r1, 1),
        m2⟩ := by
        change |(r1 : ℤ) - (r1 : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
      have a2 : ((vonNeumannGridGraph n 3).induce (LB : Set _)).Adj ⟨(r1, 1), m2⟩ ⟨(rm, 1),
        m3⟩ := by
        change |(r1 : ℤ) - (rm : ℤ)| + |(1 : ℤ) - 1| = 1; rw [sub_self, abs_zero, add_zero]
        cases hb : b <;> simp only [r1, rm, hb, Bool.false_eq_true, ↓reduceIte] <;>
          push_cast <;> ring_nf <;> norm_num
      have a3 : ((vonNeumannGridGraph n 3).induce (LB : Set _)).Adj ⟨(rm, 1), m3⟩ ⟨(r2, 1),
        m4⟩ := by
        change |(rm : ℤ) - (r2 : ℤ)| + |(1 : ℤ) - 1| = 1; rw [sub_self, abs_zero, add_zero]
        cases hb : b <;> simp only [rm, r2, hb, Bool.false_eq_true, ↓reduceIte] <;>
          push_cast <;> ring_nf <;> norm_num
      have a4 : ((vonNeumannGridGraph n 3).induce (LB : Set _)).Adj ⟨(r2, 1), m4⟩ ⟨(r2, 2),
        m5⟩ := by
        change |(r2 : ℤ) - (r2 : ℤ)| + |(1 : ℤ) - 2| = 1; norm_num
      exact ⟨_, _, rfl, rfl,
        a1.reachable.trans (a2.reachable.trans (a3.reachable.trans a4.reachable))⟩
    have v0 : ((0 : Fin 3) : ℕ) = 0 := rfl
    have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
    have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    have hnorow : ¬ hasRow (longBend r b) := by
      rintro ⟨q, hq⟩
      have h0 := hq (by simp [fullRow] : (q, 0) ∈ fullRow q)
      have h2 := hq (by simp [fullRow] : (q, 2) ∈ fullRow q)
      cases b <;> simp only [longBend, Bool.false_eq_true, ↓reduceIte, mem_insert,
        mem_singleton, Prod.mk.injEq, Fin.ext_iff, v0, v1, v2] at h0 h2 <;> omega
    have hnosb : ¬ hasSB (longBend r b) := by
      rintro ⟨q, b', hq⟩
      cases b'
      · have h0 := hq (by simp [sBend] : (⟨q.1 + 1, by omega⟩, 0) ∈ sBend q false)
        have h2 := hq (by simp [sBend] : (⟨q.1, by omega⟩, 2) ∈ sBend q false)
        cases b <;> simp only [longBend, Bool.false_eq_true, ↓reduceIte, mem_insert,
          mem_singleton, Prod.mk.injEq, Fin.ext_iff, v0, v1, v2] at h0 h2 <;> omega
      · have h0 := hq (by simp [sBend] : (⟨q.1, by omega⟩, 0) ∈ sBend q true)
        have h2 := hq (by simp [sBend] : (⟨q.1 + 1, by omega⟩, 2) ∈ sBend q true)
        cases b <;> simp only [longBend, Bool.false_eq_true, ↓reduceIte, mem_insert,
          mem_singleton, Prod.mk.injEq, Fin.ext_iff, v0, v1, v2] at h0 h2 <;> omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcard5⟩, hblk⟩, hnorow,
      hnosb⟩
  · rcases p₁ with ⟨r₁, b₁⟩; rcases p₂ with ⟨r₂, b₂⟩
    dsimp at heq
    have v0 : ((0 : Fin 3) : ℕ) = 0 := rfl
    have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
    have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    cases b₁ <;> cases b₂
    · have h2 : ((⟨r₁.1, by omega⟩ : Fin n), (2 : Fin 3)) ∈ longBend r₂ false :=
        heq ▸ by simp [longBend]
      simp only [longBend, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
        Prod.mk.injEq] at h2
      rcases h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hr, _⟩
      any_goals exact absurd hc (by decide)
      · exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hr)) rfl
    · exfalso
      have h0 : ((⟨r₁.1 + 2, by omega⟩ : Fin n), (0 : Fin 3)) ∈ longBend r₂ true :=
        heq ▸ by simp [longBend]
      have h2 : ((⟨r₁.1, by omega⟩ : Fin n), (2 : Fin 3)) ∈ longBend r₂ true :=
        heq ▸ by simp [longBend]
      simp only [longBend, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq] at h0 h2
      have e0 : r₁.1 + 2 = r₂.1 := by
        rcases h0 with ⟨hr, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
        · exact congrArg Fin.val hr
        all_goals exact absurd hc (by decide)
      have e2 : r₁.1 = r₂.1 + 2 := by
        rcases h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hr, _⟩
        any_goals exact absurd hc (by decide)
        · exact congrArg Fin.val hr
      omega
    · exfalso
      have h0 : ((⟨r₁.1, by omega⟩ : Fin n), (0 : Fin 3)) ∈ longBend r₂ false :=
        heq ▸ by simp [longBend]
      have h2 : ((⟨r₁.1 + 2, by omega⟩ : Fin n), (2 : Fin 3)) ∈ longBend r₂ false :=
        heq ▸ by simp [longBend]
      simp only [longBend, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
        Prod.mk.injEq] at h0 h2
      have e0 : r₁.1 = r₂.1 + 2 := by
        rcases h0 with ⟨hr, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
        · exact congrArg Fin.val hr
        all_goals exact absurd hc (by decide)
      have e2 : r₁.1 + 2 = r₂.1 := by
        rcases h2 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hr, _⟩
        any_goals exact absurd hc (by decide)
        · exact congrArg Fin.val hr
      omega
    · have h0 : ((⟨r₁.1, by omega⟩ : Fin n), (0 : Fin 3)) ∈ longBend r₂ true :=
        heq ▸ by simp [longBend]
      simp only [longBend, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq] at h0
      rcases h0 with ⟨hr, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
      · exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hr)) rfl
      all_goals exact absurd hc (by decide)
  · rcases mem_filter.mp hE with ⟨hEB, hnorow, hnosb⟩
    rcases mem_filter.mp hEB with ⟨hEc, u, v, hu, hv, ⟨w⟩⟩
    have hE5 : E.card = 5 := (mem_filter.mp hEc).2
    have v0 : ((0 : Fin 3) : ℕ) = 0 := rfl
    have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
    have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    have h01 : ∃ r1 : Fin n, (r1, 0) ∈ E ∧ (r1, 1) ∈ E := by
      have hgo : ∀ {a b : {z // z ∈ E}}
          (q : ((vonNeumannGridGraph n 3).induce (E : Set _)).Walk a b),
          (a.1.2 : ℕ) = 0 → 1 ≤ (b.1.2 : ℕ) → ∃ r1, (r1, 0) ∈ E ∧ (r1, 1) ∈ E := by
        intro a b q; induction q with
        | nil => intro h1 h2; omega
        | @cons s t _ hst _ ih =>
          intro h1 h2
          by_cases ht0 : (t.1.2 : ℕ) = 0
          · exact ih ht0 h2
          · have hs_step := (vnAdj_iff_nat (p := s.1) (q := t.1)).mp hst
            have htc : (t.1.2 : ℕ) = 1 := by omega
            have hsr : (s.1.1 : ℕ) = (t.1.1 : ℕ) := by omega
            have hse : s.1 = (s.1.1, 0) := Prod.ext rfl (Fin.ext h1)
            have hte : t.1 = (s.1.1, 1) := Prod.ext (Fin.ext hsr.symm) (Fin.ext htc)
            exact ⟨s.1.1, hse ▸ s.2, hte ▸ t.2⟩
      exact hgo w hu (by omega)
    have h12 : ∃ r2 : Fin n, (r2, 1) ∈ E ∧ (r2, 2) ∈ E := by
      have hgo : ∀ {a b : {z // z ∈ E}}
          (q : ((vonNeumannGridGraph n 3).induce (E : Set _)).Walk a b),
          (a.1.2 : ℕ) ≤ 1 → (b.1.2 : ℕ) = 2 → ∃ r2, (r2, 1) ∈ E ∧ (r2, 2) ∈ E := by
        intro a b q; induction q with
        | nil => intro h1 h2; omega
        | @cons s t _ hst _ ih =>
          intro h1 h2
          by_cases ht1 : (t.1.2 : ℕ) ≤ 1
          · exact ih ht1 h2
          · have hs_step := (vnAdj_iff_nat (p := s.1) (q := t.1)).mp hst
            have := t.1.2.2
            have hsc : (s.1.2 : ℕ) = 1 := by omega
            have htc : (t.1.2 : ℕ) = 2 := by omega
            have hsr : (s.1.1 : ℕ) = (t.1.1 : ℕ) := by omega
            have hse : s.1 = (s.1.1, 1) := Prod.ext rfl (Fin.ext hsc)
            have hte : t.1 = (s.1.1, 2) := Prod.ext (Fin.ext hsr.symm) (Fin.ext htc)
            exact ⟨s.1.1, hse ▸ s.2, hte ▸ t.2⟩
      exact hgo w (by omega) hv
    rcases h01 with ⟨r1, hr10, hr11⟩
    rcases h12 with ⟨r2, hr21, hr22⟩
    have hr12_ne : r1 ≠ r2 := fun heq ↦ hnorow ⟨r1, fun z hz ↦ by
      subst heq; simp only [fullRow, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption⟩
    have hr12_not_step : ¬ ((r2 : ℕ) = (r1 : ℕ) + 1 ∨ (r1 : ℕ) = (r2 : ℕ) + 1) :=
      fun hstep ↦ hnosb (by
        rcases hstep with hup | hdn
        · refine ⟨⟨r1.1, by omega⟩, true, fun z hz ↦ ?_⟩
          simp only [sBend, ↓reduceIte, mem_insert, mem_singleton,
            show (⟨r1.1 + 1, by omega⟩ : Fin n) = r2 from Fin.ext hup.symm] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · refine ⟨⟨r2.1, by omega⟩, false, fun z hz ↦ ?_⟩
          simp only [sBend, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
            show (⟨r2.1 + 1, by omega⟩ : Fin n) = r1 from Fin.ext hdn.symm] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    have hne_r : (r1 : ℕ) ≠ (r2 : ℕ) := fun h ↦ hr12_ne (Fin.ext h)
    let Q1 : Finset (Fin n × Fin 3) := {(r1, 0), (r1, 1)}
    let Q2 : Finset (Fin n × Fin 3) := {(r2, 1), (r2, 2)}
    let Q : Finset (Fin n × Fin 3) := {(r1, 0), (r1, 1), (r2, 1), (r2, 2)}
    have hQsub : Q ⊆ E := fun z hz ↦ by
      simp only [Q, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hQ4 : Q.card = 4 := by
      simp only [Q]
      rw [card_insert_of_notMem (by simp [Prod.ext_iff, hr12_ne]),
        card_insert_of_notMem (by simp [Prod.ext_iff, hr12_ne]),
        card_pair (by simp [Prod.ext_iff])]
    obtain ⟨x, hx⟩ :=
      card_eq_one.mp (show (E \ Q).card = 1 by rw [card_sdiff_of_subset hQsub, hE5, hQ4])
    have hxm := mem_sdiff.mp (hx ▸ mem_singleton_self x)
    have hE_eq : E = insert x Q := by
      ext z; simp only [mem_insert]
      exact ⟨fun hz ↦ if hzQ : z ∈ Q then Or.inr hzQ
          else Or.inl (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hz, hzQ⟩)),
        fun h ↦ by
          rcases h with rfl | hz
          · exact hxm.1
          · exact hQsub hz⟩
    have hxr12 : x ≠ (r1, 2) := fun h ↦ hnorow ⟨r1, fun z hz ↦ by
      rw [hE_eq, h]; simp only [fullRow, Q, mem_insert, mem_singleton] at hz ⊢; tauto⟩
    have hxr20 : x ≠ (r2, 0) := fun h ↦ hnorow ⟨r2, fun z hz ↦ by
      rw [hE_eq, h]; simp only [fullRow, Q, mem_insert, mem_singleton] at hz ⊢; tauto⟩
    have hQ_disj : ∀ a ∈ Q1, ∀ b ∈ Q2, ¬ (vonNeumannGridGraph n 3).Adj a b := by
      intro a ha b hb hab
      have hs := vnAdj_iff_nat.mp hab
      simp only [Q1, Q2, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [v0, v1, v2] at hs <;> omega
    have hu_cases : u.1 = x ∨ u.1 = (r1, 0) := by
      have huE : u.1 ∈ insert x Q := hE_eq ▸ u.2
      simp only [Q, mem_insert, mem_singleton] at huE
      rcases huE with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      all_goals exfalso; have := congrArg (fun p : Fin n × Fin 3 ↦ (p.2 : ℕ)) h
                simp only [hu, v1, v2] at this; omega
    have hv_cases : v.1 = x ∨ v.1 = (r2, 2) := by
      have hvE : v.1 ∈ insert x Q := hE_eq ▸ v.2
      simp only [Q, mem_insert, mem_singleton] at hvE
      rcases hvE with h | h | h | h | h
      · exact Or.inl h
      · exfalso; have := congrArg (fun p : Fin n × Fin 3 ↦ (p.2 : ℕ)) h
        simp only [hv, v0] at this; omega
      · exfalso; have := congrArg (fun p : Fin n × Fin 3 ↦ (p.2 : ℕ)) h
        simp only [hv, v1] at this; omega
      · exfalso; have := congrArg (fun p : Fin n × Fin 3 ↦ (p.2 : ℕ)) h
        simp only [hv, v1] at this; omega
      · exact Or.inr h
    have hxA : ∃ a ∈ Q1, (vonNeumannGridGraph n 3).Adj x a := by
      by_contra hno; push Not at hno
      rcases hu_cases with hux | hu1
      · have hxQ2 : ∀ b ∈ Q2, ¬ (vonNeumannGridGraph n 3).Adj x b := fun b hb hxb ↦ by
          have hs := (vnAdj_iff_nat (p := x) (q := b)).mp hxb
          have hxc : (x.2 : ℕ) = 0 := by rw [← hux, hu]
          rcases mem_insert.mp hb with hb1 | hb2
          · rw [hb1] at hs; dsimp only at hs; rw [hxc, v1] at hs
            have hxr : (x.1 : ℕ) = (r2 : ℕ) := by omega
            exact hxr20 (Prod.ext (Fin.ext hxr) (Fin.ext hxc))
          · rw [mem_singleton.mp hb2] at hs; dsimp only at hs; rw [hxc, v2] at hs; omega
        have hvx := mem_singleton.mp (not_induce_walk_of_cut (A := {x})
          (fun a ha b hb hbn hab ↦ by
            rw [mem_singleton.mp ha] at hab
            have hb' : b ∈ insert x Q := hE_eq ▸ hb
            simp only [Q, mem_insert, mem_singleton] at hb'
            rcases hb' with rfl | rfl | rfl | rfl | rfl
            · exact hbn (mem_singleton_self _)
            · exact hno _ (mem_insert_self _ _) hab
            · exact hno _ (mem_insert_of_mem (mem_singleton_self _)) hab
            · exact hxQ2 _ (mem_insert_self _ _) hab
            · exact hxQ2 _ (mem_insert_of_mem (mem_singleton_self _)) hab)
          w (mem_singleton.mpr hux))
        have := hu; rw [hux, ← hvx, hv] at this; omega
      · have hvQ1 := not_induce_walk_of_cut (A := Q1)
          (fun a ha b hb hbn hab ↦ by
            have hb' : b ∈ insert x Q := hE_eq ▸ hb
            simp only [Q, mem_insert, mem_singleton] at hb'
            rcases hb' with rfl | rfl | rfl | rfl | rfl
            · exact hno a ha hab.symm
            · exact hbn (mem_insert_self _ _)
            · exact hbn (mem_insert_of_mem (mem_singleton_self _))
            · exact hQ_disj a ha _ (mem_insert_self _ _) hab
            · exact hQ_disj a ha _ (mem_insert_of_mem (mem_singleton_self _)) hab)
          w (hu1 ▸ mem_insert_self _ _)
        simp only [Q1, mem_insert, mem_singleton] at hvQ1
        rcases hvQ1 with h | h <;>
          (have := congrArg (fun p : Fin n × Fin 3 ↦ (p.2 : ℕ)) h
           simp only [hv, v0, v1] at this; omega)
    have hxB : ∃ b ∈ Q2, (vonNeumannGridGraph n 3).Adj x b := by
      by_contra hno; push Not at hno
      rcases hv_cases with hvx | hv2
      · have hxc2 : (x.2 : ℕ) = 2 := by rw [← hvx, hv]
        have hxQ1 : ∀ a ∈ Q1, ¬ (vonNeumannGridGraph n 3).Adj a x := fun a ha hax ↦ by
          have hs := (vnAdj_iff_nat (p := a) (q := x)).mp hax
          rcases mem_insert.mp ha with ha0 | ha1
          · rw [ha0] at hs; dsimp only at hs; rw [hxc2, v0] at hs; omega
          · rw [mem_singleton.mp ha1] at hs; dsimp only at hs; rw [hxc2, v1] at hs
            have hxr : (x.1 : ℕ) = (r1 : ℕ) := by omega
            exact hxr12 (Prod.ext (Fin.ext hxr) (Fin.ext hxc2))
        have hu1 : u.1 = (r1, 0) := hu_cases.resolve_left fun hux ↦ by
          rw [hux, hxc2] at hu; omega
        have hvQ1 := not_induce_walk_of_cut (A := Q1)
          (fun a ha b hb hbn hab ↦ by
            have hb' : b ∈ insert x Q := hE_eq ▸ hb
            simp only [Q, mem_insert, mem_singleton] at hb'
            rcases hb' with rfl | rfl | rfl | rfl | rfl
            · exact hxQ1 a ha hab
            · exact hbn (mem_insert_self _ _)
            · exact hbn (mem_insert_of_mem (mem_singleton_self _))
            · exact hQ_disj a ha _ (mem_insert_self _ _) hab
            · exact hQ_disj a ha _ (mem_insert_of_mem (mem_singleton_self _)) hab)
          w (hu1 ▸ mem_insert_self _ _)
        simp only [Q1, mem_insert, mem_singleton] at hvQ1
        rcases hvQ1 with h | h <;>
          (have := congrArg (fun p : Fin n × Fin 3 ↦ (p.2 : ℕ)) h
           simp only [hv, v0, v1] at this; omega)
      · have hvA := not_induce_walk_of_cut (A := insert x Q1)
          (fun a ha b hb hbn hab ↦ by
            have hb' : b ∈ insert x Q := hE_eq ▸ hb
            simp only [Q, mem_insert, mem_singleton] at hb'
            rcases hb' with rfl | rfl | rfl | rfl | rfl
            · exact hbn (mem_insert_self _ _)
            · exact hbn (mem_insert_of_mem (mem_insert_self _ _))
            · exact hbn (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            · rcases mem_insert.mp ha with rfl | ha1
              · exact hno _ (mem_insert_self _ _) hab
              · exact hQ_disj a ha1 _ (mem_insert_self _ _) hab
            · rcases mem_insert.mp ha with rfl | ha1
              · exact hno _ (mem_insert_of_mem (mem_singleton_self _)) hab
              · exact hQ_disj a ha1 _ (mem_insert_of_mem (mem_singleton_self _)) hab)
          w (hu_cases.elim (fun h ↦ h ▸ mem_insert_self _ _)
            fun h ↦ h ▸ mem_insert_of_mem (mem_insert_self _ _))
        rw [hv2] at hvA; simp only [Q1, mem_insert, mem_singleton] at hvA
        rcases hvA with h | h | h
        · exact hxm.2 (h ▸ mem_insert_of_mem (mem_insert_of_mem
            (mem_insert_of_mem (mem_singleton_self _))))
        · exact hr12_ne (Prod.mk.inj h).1.symm
        · exact hr12_ne (Prod.mk.inj h).1.symm
    have hx_bridge : ∃ a ∈ Q1, ∃ b ∈ Q2,
        (vonNeumannGridGraph n 3).Adj x a ∧ (vonNeumannGridGraph n 3).Adj x b :=
      ⟨(hxA.choose), hxA.choose_spec.1, (hxB.choose), hxB.choose_spec.1,
        hxA.choose_spec.2, hxB.choose_spec.2⟩
    clear hxA hxB hQ_disj hu_cases hv_cases w hu hv hEB hEc hnosb hQsub hQ4 hx
    rcases hx_bridge with ⟨a, ha, b, hb, hxa, hxb⟩
    have hsa := (vnAdj_iff_nat (p := x) (q := a)).mp hxa
    have hsb := (vnAdj_iff_nat (p := x) (q := b)).mp hxb
    clear hxa hxb
    have hxc_lt : (x.2 : ℕ) < 3 := x.2.2
    have hne_12 : ¬ ((x.1 : ℕ) = (r1 : ℕ) ∧ (x.2 : ℕ) = 2) :=
      fun ⟨h1, h2⟩ ↦ hxr12 (Prod.ext (Fin.ext h1) (Fin.ext h2))
    have hne_20 : ¬ ((x.1 : ℕ) = (r2 : ℕ) ∧ (x.2 : ℕ) = 0) :=
      fun ⟨h1, h2⟩ ↦ hxr20 (Prod.ext (Fin.ext h1) (Fin.ext h2))
    have ha_cases : (a.1 : ℕ) = (r1 : ℕ) ∧ ((a.2 : ℕ) = 0 ∨ (a.2 : ℕ) = 1) := by
      rcases mem_insert.mp ha with rfl | ha1
      · exact ⟨rfl, Or.inl rfl⟩
      · rw [mem_singleton.mp ha1]; exact ⟨rfl, Or.inr rfl⟩
    have hb_cases : (b.1 : ℕ) = (r2 : ℕ) ∧ ((b.2 : ℕ) = 1 ∨ (b.2 : ℕ) = 2) := by
      rcases mem_insert.mp hb with rfl | hb2
      · exact ⟨rfl, Or.inl rfl⟩
      · rw [mem_singleton.mp hb2]; exact ⟨rfl, Or.inr rfl⟩
    have hx_col1 : (x.2 : ℕ) = 1 ∧
        (((r2 : ℕ) = (r1 : ℕ) + 2 ∧ (x.1 : ℕ) = (r1 : ℕ) + 1) ∨
         ((r1 : ℕ) = (r2 : ℕ) + 2 ∧ (x.1 : ℕ) = (r2 : ℕ) + 1)) := by
      omega
    rcases hx_col1 with ⟨hxc, ⟨hr_eq, hxr⟩ | ⟨hr_eq, hxr⟩⟩
    · have hr1_lt : r1.1 < n - 2 := by have := r2.2; omega
      have hr2' : (⟨r1.1 + 2, by omega⟩ : Fin n) = r2 := Fin.ext hr_eq.symm
      have hx' : x = (⟨r1.1 + 1, by omega⟩, 1) := Prod.ext (Fin.ext hxr) (Fin.ext hxc)
      refine ⟨(⟨r1.1, hr1_lt⟩, true), mem_univ _, ?_⟩
      ext z
      simp only [hE_eq, hx', longBend, Q, ↓reduceIte, hr2', mem_insert, mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp,
        by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩
    · have hr2_lt : r2.1 < n - 2 := by have := r1.2; omega
      have hr1' : (⟨r2.1 + 2, by omega⟩ : Fin n) = r1 := Fin.ext hr_eq.symm
      have hx' : x = (⟨r2.1 + 1, by omega⟩, 1) := Prod.ext (Fin.ext hxr) (Fin.ext hxc)
      refine ⟨(⟨r2.1, hr2_lt⟩, false), mem_univ _, ?_⟩
      ext z
      simp only [hE_eq, hx', longBend, Q, Bool.false_eq_true, ↓reduceIte, hr1',
        mem_insert, mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp,
        by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩

private lemma card_blocking_strip3_5 {n : ℕ} (hn : 2 ≤ n) :
    (blockingStates n 3 5).card =
      n * (3 * n - 3).choose 2 + 6 * (n - 1) * (n - 2) + 2 * (n - 2) := by
  classical
  let hasRow (E : Finset (Fin n × Fin 3)) : Prop := ∃ r, strip3FullRow r ⊆ E
  let hasSB (E : Finset (Fin n × Fin 3)) : Prop := ∃ r b, strip3SBend hn r b ⊆ E
  let B := blockingStates n 3 5
  have h1 := card_filter_add_card_filter_not (s := B) hasRow
  have h2 := card_filter_add_card_filter_not (s := B.filter fun E ↦ ¬ hasRow E) hasSB
  simp only [filter_filter] at h2
  have ⟨hC1, hC2⟩ := card_blocking_strip3_5_c12 hn
  have hC3 : (B.filter fun E ↦ ¬ hasRow E ∧ ¬ hasSB E).card = 2 * (n - 2) :=
    card_blocking_strip3_5_c3 hn
  change B.card = _
  rw [← h1, ← h2, ← add_assoc, hC3]
  exact congrArg (· + 2 * (n - 2)) (congrArg₂ (· + ·) hC1 hC2)

/-- **Exact `(n, 3)` Strip Terminal-State Formulas** (`main.tex:3108–3115`): proves all six
combinatorial and polynomial closed forms for `p_{n, 3}(n, 3 n - d)` (`d = 0..5`). -/
theorem exact_terminalStateCount_strip3 {n : ℕ} (hn : 1 ≤ n) :
    let x : ℝ := (n : ℝ)
    terminalStateCount n 3 (3 * n) = 1 ∧
    terminalStateCount n 3 (3 * n - 1) = 3 * n ∧
    (terminalStateCount n 3 (3 * n - 2) : ℝ) = (3 / 2) * (3 * x ^ 2 - x) ∧
    (terminalStateCount n 3 (3 * n - 3) : ℝ) = (9 / 2) * (x ^ 3 - x ^ 2) ∧
    (2 ≤ n → terminalStateCount n 3 (3 * n - 4) =
      (3 * n).choose (3 * n - 4) - n * (3 * n - 3) - 2 * (n - 1) ∧
      (terminalStateCount n 3 (3 * n - 4) : ℝ) =
        (1 / 8) * (27 * x ^ 4 - 54 * x ^ 3 + 9 * x ^ 2 + 2 * x + 16)) ∧
    (2 ≤ n → terminalStateCount n 3 (3 * n - 5) =
        (3 * n).choose (3 * n - 5) - n * (3 * n - 3).choose 2 - 6 * (n - 1) * (n - 2) - 2 * (n -
          2) ∧
      (terminalStateCount n 3 (3 * n - 5) : ℝ) =
        (1 / 40) * (81 * x ^ 5 - 270 * x ^ 4 + 135 * x ^ 3 + 30 * x ^ 2 + 424 * x - 320)) := by
  classical
  have hch_poly : ∀ (M d : ℕ), d ≤ M → (d.factorial : ℝ) * (M.choose (M - d) : ℝ) =
      (M.descFactorial d : ℝ) := fun M d hd ↦ by
    rw [_root_.Nat.choose_symm hd]
    exact_mod_cast (_root_.Nat.descFactorial_eq_factorial_mul_choose M d).symm
  have hdesc_cast : ∀ (M r : ℕ), r ≤ M → (M.descFactorial (r + 1) : ℝ) =
      (M.descFactorial r : ℝ) * ((M : ℝ) - (r : ℝ)) := fun M r h ↦ by
    rw [_root_.Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, mul_comm]
  have hd_eq : ∀ d ≤ 3 * n, terminalStateCount n 3 (3 * n - d) +
      (blockingStates n 3 d).card = (3 * n).choose (3 * n - d) :=
    fun d hd ↦ by
      rw [mul_comm 3 n] at hd ⊢
      exact terminalStateCount_add_blocking hn (by omega) hd
  have hmin := vonNeumannBlocksLR_card_and_min (n := n) (m := 3) (by omega)
  refine ⟨?_, ?_, ?_, ?_, fun hn2 ↦ ?_, fun hn2 ↦ ?_⟩
  · have h := hd_eq 0 (by omega); rw [hmin.2.1 0 (by omega)] at h; simpa using h
  · have h := hd_eq 1 (by omega); rw [hmin.2.1 1 (by omega), add_zero,
      _root_.Nat.choose_symm (by omega), _root_.Nat.choose_one_right] at h; exact h
  · have h := hd_eq 2 (by omega); rw [hmin.2.1 2 (by omega), add_zero] at h
    have hp := hch_poly (3 * n) 2 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), Nat.descFactorial_zero,
      show (2 : ℕ).factorial = 2 from rfl] at hp
    rw [h]; push_cast at hp ⊢; linarith
  · have h := hd_eq 3 (by omega); rw [hmin.2.2] at h
    have hr := congrArg (Nat.cast (R := ℝ)) h
    have hp := hch_poly (3 * n) 3 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
      Nat.descFactorial_zero, show (3 : ℕ).factorial = 6 from rfl] at hp
    push_cast at hr hp ⊢; linarith
  · have h := hd_eq 4 (by omega)
    rw [card_blocking_succ hn le_rfl, show n * 3 = 3 * n by ring,
      show 2 * (3 - 2) * (n - 1) = 2 * (n - 1) by ring] at h
    refine ⟨by omega, ?_⟩
    have hr := congrArg (Nat.cast (R := ℝ)) h
    have hp := hch_poly (3 * n) 4 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
      hdesc_cast _ _ (by omega), Nat.descFactorial_zero,
      show (4 : ℕ).factorial = 24 from rfl] at hp
    have hs1 : ((3 * n - 3 : ℕ) : ℝ) = 3 * (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hs2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    push_cast [hs1, hs2] at hr hp ⊢; linarith
  · have h := hd_eq 5 (by omega)
    rw [card_blocking_strip3_5 hn2] at h
    refine ⟨by omega, ?_⟩
    have hr := congrArg (Nat.cast (R := ℝ)) h
    have hp := hch_poly (3 * n) 5 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
      hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), Nat.descFactorial_zero,
      show (5 : ℕ).factorial = 120 from rfl] at hp
    have hc2 : (2 : ℝ) * ((3 * n - 3).choose 2 : ℝ) = (3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4) := by
      have h2 := hch_poly (3 * n - 3) 2 (by omega)
      rw [_root_.Nat.choose_symm (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
        Nat.descFactorial_zero, show (2 : ℕ).factorial = 2 from rfl,
        Nat.cast_sub (by omega : 3 ≤ 3 * n)] at h2
      push_cast at h2; linarith
    have hs1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hs2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul] at hr
    have hmul : (n : ℝ) * ((3 * n - 3).choose 2 : ℝ) =
        (n : ℝ) * (3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4) / 2 := by
      have := congrArg ((n : ℝ) * ·) hc2; linarith
    push_cast [hs1, hs2] at hr hp ⊢; linarith


/-- **Exact Lagrange Interpolants `P(2, j)` and `P(3, j)` and Factorizations**
(`main.tex:2947–2949, 2970–2972`): `P(2, j)` matches `terminalStates2D 2 j` for all `j ∈ [0, 4]`,
`P(3, j)` matches `terminalStates2D 3 j` for all `j ∈ [0, 9]`, and both factored polynomial
identities hold for all `x : ℝ`. -/
theorem terminalStates2D_lagrange_interpolants :
    (∀ j ≤ 4, (terminalStates2D 2 j : ℝ) =
      (1 / 24) * (9 * (j : ℝ) ^ 4 - 86 * (j : ℝ) ^ 3 + 243 * (j : ℝ) ^ 2 - 166 * (j : ℝ))) ∧
    (∀ x : ℝ, (1 / 24) * (9 * x ^ 4 - 86 * x ^ 3 + 243 * x ^ 2 - 166 * x) =
      (1 / 24) * (x - 1) * x * (9 * x ^ 2 - 77 * x + 166)) ∧
    (∀ j ≤ 9, (terminalStates2D 3 j : ℝ) =
      (1 / 362880) * (502 * (j : ℝ) ^ 9 - 18945 * (j : ℝ) ^ 8 + 291552 * (j : ℝ) ^ 7 -
        2350026 * (j : ℝ) ^ 6 + 10651494 * (j : ℝ) ^ 5 - 27496665 * (j : ℝ) ^ 4 +
        40248308 * (j : ℝ) ^ 3 - 31279644 * (j : ℝ) ^ 2 + 9953424 * (j : ℝ))) ∧
    (∀ x : ℝ, (1 / 362880) * (502 * x ^ 9 - 18945 * x ^ 8 + 291552 * x ^ 7 -
        2350026 * x ^ 6 + 10651494 * x ^ 5 - 27496665 * x ^ 4 +
        40248308 * x ^ 3 - 31279644 * x ^ 2 + 9953424 * x) =
      (1 / 362880) * (x - 2) * (x - 1) * x * (502 * x ^ 6 - 17439 * x ^ 5 + 238231 * x ^ 4 -
        1600455 * x ^ 3 + 5373667 * x ^ 2 - 8174754 * x + 4976712)) := by
  have h2 := exact_terminalStates2D_square 2
  have h3 := exact_terminalStates2D_square 3
  have hs3 := exact_terminalStateCount_strip3 (n := 3) (by omega)
  refine ⟨fun j hj ↦ ?_, fun x ↦ by ring, fun j hj ↦ ?_, fun x ↦ by ring⟩
  · interval_cases j
    · rw [h2.1 0 (by omega)]; norm_num
    · rw [h2.1 1 (by omega)]; norm_num
    · rw [h2.2.1 le_rfl, show (2 - 2 : ℕ) = 0 from rfl, range_zero, sum_empty]; norm_num
    · rw [h2.2.2.2 3 (by omega), show (2 ^ 2 : ℕ).choose 3 = 4 by decide]; norm_num
    · rw [h2.2.2.2 4 (by omega), show (2 ^ 2 : ℕ).choose 4 = 1 by decide]; norm_num
  · interval_cases j
    · rw [h3.1 0 (by omega)]; norm_num
    · rw [h3.1 1 (by omega)]; norm_num
    · rw [h3.1 2 (by omega)]; norm_num
    · rw [h3.2.1 (by omega), show (3 - 2 : ℕ) = 1 from rfl, sum_range_one, motzkinNum_eq_motzkin,
        PaperLib.BoundedKingPath.motzkin_zero]; norm_num
    · have h4 : (terminalStates2D 3 4 : ℝ) = 67 := by
        simpa [terminalStates2D_eq_count] using (hs3.2.2.2.2.2 (by omega)).2.trans (by norm_num)
      rw [h4]; norm_num
    · have h5 : (terminalStates2D 3 5 : ℝ) = 104 := by
        simpa [terminalStates2D_eq_count] using (hs3.2.2.2.2.1 (by omega)).2.trans (by norm_num)
      rw [h5]; norm_num
    · rw [show (6 : ℕ) = 3 ^ 2 - 3 from rfl, h3.2.2.1 (by omega),
        show (3 ^ 2 : ℕ).choose (3 ^ 2 - 3) - 3 = 81 by decide]; norm_num
    · rw [h3.2.2.2 7 (by omega), show (3 ^ 2 : ℕ).choose 7 = 36 by decide]; norm_num
    · rw [h3.2.2.2 8 (by omega), show (3 ^ 2 : ℕ).choose 8 = 9 by decide]; norm_num
    · rw [h3.2.2.2 9 (by omega), show (3 ^ 2 : ℕ).choose 9 = 1 by decide]; norm_num

end Papers.arxiv_2410_11874
