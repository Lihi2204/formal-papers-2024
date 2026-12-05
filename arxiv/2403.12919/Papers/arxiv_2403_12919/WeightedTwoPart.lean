/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2403_12919.Defs

import PaperLib.Analysis.Convex.Maclaurin
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Part Weighted Graphs: Proofs of (A3) and (A4) for $a = 2$

Formalization of Section 3.3 of Gao–Jiang–Liu–Sankar, *Generalized Ramsey–Turán density for
cliques*: the two-part weighted graph $R(p, P; q, Q)$, its $K_m$-density formula, and the
strict-improvement lemmas for (A3) and (A4) at $a = 2$ and $2 \le m \le P + Q$.

## Main declarations

- `twoPartWeightedGraph`, `twoPartWeightedGraph_thresholdGraph_colorable`,
  `cliqueDensity_twoPartWeightedGraph`: $R(p, P; q, Q)$ and its exact $K_m$-density formula.
- `exists_twoPart_flip_strict_gt`: vertex-flip improvement (Lemma `\ref{P3-1}`).
- `twoPartBasis`, `twoPartBasis_eq_mul_sum`, `exists_pos_coeffs_cliqueDensity_twoPart`:
  positive basis expansion (Lemma `\ref{P3-2a}`).
- `twoPartShift_factor_lt`, `twoPartShift_bounds`, `twoPartShift_rem_sum_lt`,
  `twoPartBasis_le_shift`, `not_twoPartBasis_strict_lt_shift_of_pos`,
  `twoPartBasis_zero_lt_shift`, `cliqueDensity_twoPart_lt_shift`,
  `exists_twoPart_shift_strict_gt`: part-shifting improvement (Claim `\ref{clm:pq}`,
  Claim `\ref{clm:NmrR}` + disproof of its literal strict bound, Lemma `\ref{P3-2}`).
- `exists_twoPart_equal_strict_gt`: equal-part averaging improvement (Lemma `\ref{P3-3}`).

## Source correspondence

Matches `main.tex`, Section 3.3 (lines 1017–1232): lines 1019–1020,
Lemma `\ref{P3-1}`, Lemma `\ref{P3-2a}`, Claim `\ref{clm:pq}`, Claim `\ref{clm:NmrR}`,
Lemma `\ref{P3-2}`, and Lemma `\ref{P3-3}`. See `README.md#formalization-notes` for Discrepancy 1
(Claim `\ref{clm:NmrR}`: the literal strict inequality $N_{m, r}(R) < N_{m, r}(R')$ for all
$0 \le r \le m / 2$ fails at $P = 3, Q = 1, m = 2, r = 1, p = 1/6, q = 1/2$, disproved in
`not_twoPartBasis_strict_lt_shift_of_pos`, while the weak bound `twoPartBasis_le_shift` and
strict $r = 0$ bound `twoPartBasis_zero_lt_shift` suffice for Lemma `\ref{P3-2}`). (At
$P = Q + 1, m = P + Q$ in Lemma `\ref{P3-1}`, the single-vertex flip gives equality and
twin-averaging inside the $(Q + 1)$-part gives strict `<`.)
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Subset-Expansion Helpers for Weighted Clique Density -/

section SubsetExpansion

private lemma sum_powersetCard_split_vertex {V : Type*} [DecidableEq V]
    {A : Finset V} {u : V} (hu : u ∈ A) {k : ℕ} (hk : 1 ≤ k) (f : Finset V → ℝ) :
    ∑ S ∈ A.powersetCard k, f S = (∑ S ∈ (A.erase u).powersetCard k, f S) +
      ∑ T ∈ (A.erase u).powersetCard (k - 1), f (insert u T) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]; conv_lhs => rw [← insert_erase hu]
  rw [powersetCard_succ_insert (notMem_erase u A), sum_union, sum_image]
  · intro T₁ hT₁ T₂ hT₂ heq
    have h₁ : u ∉ T₁ := fun h ↦ notMem_erase u A ((mem_powersetCard.mp hT₁).1 h)
    have h₂ : u ∉ T₂ := fun h ↦ notMem_erase u A ((mem_powersetCard.mp hT₂).1 h)
    simpa [erase_insert h₁, erase_insert h₂] using congrArg (·.erase u) heq
  · rw [disjoint_left]; intro S hS₁ hS₂; rcases mem_image.mp hS₂ with ⟨T, _, rfl⟩
    exact notMem_erase u A ((mem_powersetCard.mp hS₁).1 (mem_insert_self u T))

private lemma two_mul_sum_range_reflect (m : ℕ) (f : ℕ → ℝ) :
    2 * ∑ x ∈ range m, f x = ∑ x ∈ range m, (f x + f (m - 1 - x)) := by
  rw [two_mul, sum_add_distrib]; congr 1; conv_rhs => rw [← sum_range_reflect]
  exact sum_congr rfl fun x hx ↦ by
    have := mem_range.mp hx; rw [show m - 1 - (m - 1 - x) = x by omega]

private lemma prod_range_lt_prod_range {k : ℕ} (hk : 1 ≤ k) {f g : ℕ → ℝ}
    (hf : ∀ j < k, 0 < f j) (hlt : ∀ j < k, f j < g j) :
    ∏ j ∈ range k, f j < ∏ j ∈ range k, g j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [prod_range_succ, prod_range_succ]
  exact mul_lt_mul' (prod_le_prod₀ (fun j hj ↦ (hf j (by have := mem_range.mp hj; omega)).le)
      (fun j hj ↦ (hlt j (by have := mem_range.mp hj; omega)).le))
    (hlt m (by omega)) (hf m (by omega)).le
    (prod_pos fun j hj ↦ (hf j (by have := mem_range.mp hj; omega)).trans
      (hlt j (by have := mem_range.mp hj; omega)))

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def edgeProd (R : WeightedGraph V) (S : Finset V) : ℝ :=
  ∏ e ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag), Sym2.lift ⟨R.eWeight, R.eWeight_symm⟩ e

private noncomputable def cliqueTerm (R : WeightedGraph V) (S : Finset V) : ℝ :=
  (∏ v ∈ S, R.vWeight v) * edgeProd R S

private lemma edgeProd_insert (R : WeightedGraph V) {u : V} {T : Finset V} (hu : u ∉ T) :
    edgeProd R (insert u T) = (∏ v ∈ T, R.eWeight u v) * edgeProd R T := by
  unfold edgeProd
  have hset : (insert u T).sym2.filter (fun e ↦ ¬ e.IsDiag) =
      T.image (fun v ↦ s(u, v)) ∪ T.sym2.filter (fun e ↦ ¬ e.IsDiag) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_filter, mem_sym2_iff, mem_insert, Sym2.mem_iff, Sym2.mk_isDiag_iff,
        mem_union, mem_image]
      refine ⟨fun ⟨hab, hne⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hab a (Or.inl rfl) with rfl | haT <;> rcases hab b (Or.inr rfl) with rfl | hbT
        · exact absurd rfl hne
        · exact Or.inl ⟨b, hbT, rfl⟩
        · exact Or.inl ⟨a, haT, Sym2.eq_swap⟩
        · exact Or.inr ⟨fun x hx ↦ hx.elim (· ▸ haT) (· ▸ hbT), hne⟩
      · rcases h with ⟨v, hvT, heq⟩ | ⟨hT, hne⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨fun x hx ↦ hx.elim (by intro h; first | exact Or.inl h | exact Or.inr (h ▸ hvT))
              (by intro h; first | exact Or.inl h | exact Or.inr (h ▸ hvT)), fun h ↦ hu (h ▸ hvT)⟩
        · exact ⟨fun x hx ↦ Or.inr (hT x hx), hne⟩
  rw [hset, prod_union, prod_image]
  · rfl
  · intro a ha _ _ hab
    rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd (mem_coe.mp ha) hu
  · rw [disjoint_left]; intro e he₁ he₂; rcases mem_image.mp he₁ with ⟨v, _, rfl⟩
    exact hu ((mem_sym2_iff.mp (mem_filter.mp he₂).1) u (Sym2.mem_mk_left u v))

private lemma cliqueTerm_insert (R : WeightedGraph V) {u : V} {T : Finset V} (hu : u ∉ T) :
    cliqueTerm R (insert u T) = R.vWeight u * (∏ v ∈ T, R.eWeight u v) * cliqueTerm R T := by
  simp only [cliqueTerm, prod_insert hu, edgeProd_insert R hu]; ring

private lemma cliqueTerm_congr {R₁ R₂ : WeightedGraph V} {S : Finset V}
    (hv : ∀ v ∈ S, R₁.vWeight v = R₂.vWeight v)
    (he : ∀ u ∈ S, ∀ v ∈ S, R₁.eWeight u v = R₂.eWeight u v) :
    cliqueTerm R₁ S = cliqueTerm R₂ S := by
  refine congrArg₂ (· * ·) (prod_congr rfl hv) (prod_congr rfl fun e hmem ↦ ?_)
  induction e using Sym2.ind with | _ a b =>
    have hS := mem_sym2_iff.mp (mem_filter.mp hmem).1
    exact he a (hS a (Sym2.mem_mk_left a b)) b (hS b (Sym2.mem_mk_right a b))

private lemma cliqueTerm_pos (R : WeightedGraph V) (S : Finset V)
    (hv : ∀ v ∈ S, 0 < R.vWeight v) (he : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 0 < R.eWeight u v) :
    0 < cliqueTerm R S := by
  refine mul_pos (prod_pos hv) (prod_pos fun e hmem ↦ ?_)
  induction e using Sym2.ind with | _ a b =>
    rcases mem_filter.mp hmem with ⟨hS, hne⟩; rw [mem_sym2_iff] at hS
    exact he a (hS a (Sym2.mem_mk_left a b)) b (hS b (Sym2.mem_mk_right a b))
      (by simpa [Sym2.mk_isDiag_iff] using hne)

private lemma cliqueDensity_eq_factorial_mul_sum_cliqueTerm (R : WeightedGraph V) (m : ℕ) :
    R.cliqueDensity m =
      (m.factorial : ℝ) * ∑ S ∈ (univ : Finset V).powersetCard m, cliqueTerm R S := by
  rw [R.cliqueDensity_eq_sum_inj m]
  set I : Finset (Fin m → V) := univ.filter Function.Injective
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset V).powersetCard m) (g := fun σ ↦ univ.image σ)
    (fun σ hσ ↦ mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ (mem_filter.mp hσ).2, card_univ, Fintype.card_fin]⟩), mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [sum_congr rfl (g := fun _ ↦ cliqueTerm R S) fun σ hσ ↦ by
      rcases mem_filter.mp hσ with ⟨hσI, hIm⟩
      have hinj : Function.Injective σ := (mem_filter.mp hσI).2
      refine congrArg₂ (· * ·) (by rw [← hIm, prod_image fun _ _ _ _ h ↦ hinj h]) ?_
      rw [prod_sigma' univ (fun i : Fin m ↦ univ.filter (fun j ↦ i < j))]
      refine prod_bij (fun q _ ↦ s(σ q.1, σ q.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro q hq; rw [mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff]
        exact ⟨fun x hx ↦ hIm ▸ (Sym2.mem_iff.mp hx).elim (· ▸ mem_image_of_mem _ (mem_univ _))
          (· ▸ mem_image_of_mem _ (mem_univ _)),
          hinj.ne (ne_of_lt (mem_filter.mp (mem_sigma.mp hq).2).2)⟩
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        have lt₁ : a₁ < b₁ := (mem_filter.mp (mem_sigma.mp h₁).2).2
        have lt₂ : a₂ < b₂ := (mem_filter.mp (mem_sigma.mp h₂).2).2
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Sigma.ext (hinj ha) (heq_of_eq (hinj hb))
        · exact False.elim (lt_asymm (lt_of_eq_of_lt (hinj ha).symm (lt_of_lt_of_eq lt₁ (hinj hb)))
            lt₂)
      · intro e he; induction e using Sym2.ind with | _ u v =>
          rcases mem_filter.mp he with ⟨hmem, hne⟩; rw [mem_sym2_iff] at hmem
          rcases mem_image.mp (hIm ▸ hmem u (Sym2.mem_mk_left u v)) with ⟨i, _, rfl⟩
          rcases mem_image.mp (hIm ▸ hmem v (Sym2.mem_mk_right (σ i) v)) with ⟨j, _, rfl⟩
          rcases lt_or_gt_of_ne (show i ≠ j from fun h ↦ hne (by simp [h])) with hlt | hgt
          · exact ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩, rfl⟩
          · exact ⟨⟨j, i⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hgt⟩⟩,
              Sym2.eq_swap⟩,
    sum_const, nsmul_eq_mul]; congr 1
  have hcardS : S.card = m := (mem_powersetCard.mp hS).2
  have hbij : (I.filter (fun σ ↦ univ.image σ = S)).card = Fintype.card (Fin m ↪ S) := by
    rw [← card_univ]
    refine card_bij
      (fun σ hσ ↦ ⟨fun i ↦ ⟨σ i, (mem_filter.mp hσ).2 ▸ mem_image_of_mem σ (mem_univ i)⟩,
        fun _ _ h ↦ (mem_filter.mp (mem_filter.mp hσ).1).2 (congrArg Subtype.val h)⟩)
      (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ heq ↦ funext fun i ↦ congrArg Subtype.val (DFunLike.congr_fun heq i))
      (fun e _ ↦ ⟨fun i ↦ (e i).val, ?_, by ext i; rfl⟩)
    have hinj' : Function.Injective (fun i : Fin m ↦ (e i).val) :=
      Subtype.val_injective.comp e.injective
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hinj'⟩,
      eq_of_subset_of_card_le (fun v hv ↦ by rcases mem_image.mp hv with ⟨i, _, rfl⟩; exact (e i).2)
        (by rw [card_image_of_injective _ hinj', card_univ, Fintype.card_fin, hcardS])⟩
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, hcardS, Fintype.card_fin,
    Nat.descFactorial_self]

private lemma sum_cliqueTerm_split_vertex (R : WeightedGraph V) (u : V) {m : ℕ} (hm : 1 ≤ m) :
    ∑ S ∈ (univ : Finset V).powersetCard m, cliqueTerm R S =
      (∑ S ∈ (univ.erase u).powersetCard m, cliqueTerm R S) +
      ∑ T ∈ (univ.erase u).powersetCard (m - 1),
        R.vWeight u * (∏ v ∈ T, R.eWeight u v) * cliqueTerm R T := by
  rw [sum_powersetCard_split_vertex (mem_univ u) hm (cliqueTerm R)]
  exact congrArg _ (sum_congr rfl fun T hT ↦
    cliqueTerm_insert R (fun h ↦ notMem_erase u _ ((mem_powersetCard.mp hT).1 h)))

private lemma sum_cliqueTerm_split_pair (R : WeightedGraph V) {u v : V} (huv : u ≠ v)
    {m : ℕ} (hm : 2 ≤ m) :
    let W := (univ.erase u).erase v
    ∑ S ∈ (univ : Finset V).powersetCard m, cliqueTerm R S =
      (∑ S ∈ W.powersetCard m, cliqueTerm R S) +
      (∑ T ∈ W.powersetCard (m - 1),
        (R.vWeight u * (∏ z ∈ T, R.eWeight u z) +
          R.vWeight v * (∏ z ∈ T, R.eWeight v z)) * cliqueTerm R T) +
      ∑ T ∈ W.powersetCard (m - 2), R.vWeight u * R.vWeight v * R.eWeight u v *
        (∏ z ∈ T, R.eWeight u z * R.eWeight v z) * cliqueTerm R T := by
  intro W; have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
  rw [sum_powersetCard_split_vertex (mem_univ u) (by omega) (cliqueTerm R),
    sum_powersetCard_split_vertex hv_mem (by omega) (cliqueTerm R),
    sum_powersetCard_split_vertex hv_mem (by omega) (fun T ↦ cliqueTerm R (insert u T)),
    show m - 1 - 1 = m - 2 by omega, add_assoc, ← add_assoc (∑ T ∈ W.powersetCard (m - 1), _),
    ← sum_add_distrib, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg _ (sum_congr rfl fun T hT ↦ ?_)) (sum_congr rfl fun T hT ↦ ?_)
  · have hT' := (mem_powersetCard.mp hT).1
    rw [cliqueTerm_insert R (fun h ↦ notMem_erase v _ (hT' h)),
      cliqueTerm_insert R (fun h ↦ notMem_erase u _ (erase_subset v _ (hT' h)))]; ring
  · have hT' := (mem_powersetCard.mp hT).1
    have huT : u ∉ T := fun h ↦ notMem_erase u _ (erase_subset v _ (hT' h))
    have hvT : v ∉ T := fun h ↦ notMem_erase v _ (hT' h)
    rw [cliqueTerm_insert R (by simp [huv, huT]), cliqueTerm_insert R hvT, prod_insert hvT,
      prod_mul_distrib]; ring

private noncomputable def avgPairGraph (R : WeightedGraph V) {u v : V} (huv : u ≠ v) :
    WeightedGraph V where
  vWeight z := if z = u ∨ z = v then (R.vWeight u + R.vWeight v) / 2 else R.vWeight z
  eWeight := R.eWeight
  vWeight_nonneg z := by
    split_ifs <;> linarith [R.vWeight_nonneg u, R.vWeight_nonneg v, R.vWeight_nonneg z]
  sum_vWeight := by
    have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
    have hsumR := R.sum_vWeight
    rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ hv_mem] at hsumR ⊢
    rw [sum_congr rfl (g := R.vWeight) fun z hz ↦ by
      simp [(mem_erase.mp hz).1, (mem_erase.mp (mem_erase.mp hz).2).1]]
    simp only [true_or, or_true, ↓reduceIte]; linarith
  eWeight_nonneg := R.eWeight_nonneg
  eWeight_le_one := R.eWeight_le_one
  eWeight_symm := R.eWeight_symm
  eWeight_self := R.eWeight_self

private lemma cliqueDensity_lt_avgPairGraph (R : WeightedGraph V) {u v : V} (huv : u ≠ v)
    (hvpos : ∀ z, 0 < R.vWeight z) (hepos : ∀ x y, x ≠ y → 0 < R.eWeight x y)
    (hne : R.vWeight u ≠ R.vWeight v) {m : ℕ} (hm₁ : 2 ≤ m) (hm₂ : m ≤ Fintype.card V)
    (hsingle :
      let W := (univ.erase u).erase v; let avg := (R.vWeight u + R.vWeight v) / 2
      ∑ T ∈ W.powersetCard (m - 1),
        (R.vWeight u * (∏ z ∈ T, R.eWeight u z) +
          R.vWeight v * (∏ z ∈ T, R.eWeight v z)) * cliqueTerm R T ≤
      ∑ T ∈ W.powersetCard (m - 1),
        (avg * (∏ z ∈ T, R.eWeight u z) + avg * (∏ z ∈ T, R.eWeight v z)) * cliqueTerm R T) :
    R.cliqueDensity m < (avgPairGraph R huv).cliqueDensity m := by
  let R' := avgPairGraph R huv; let avg : ℝ := (R.vWeight u + R.vWeight v) / 2
  have hR'u : R'.vWeight u = avg := by simp [R', avgPairGraph, avg]
  have hR'v : R'.vWeight v = avg := by simp [R', avgPairGraph, avg]
  rw [cliqueDensity_eq_factorial_mul_sum_cliqueTerm R m,
    cliqueDensity_eq_factorial_mul_sum_cliqueTerm R' m]
  refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr (Nat.factorial_pos m))
  rw [sum_cliqueTerm_split_pair R huv hm₁, sum_cliqueTerm_split_pair R' huv hm₁]
  set W : Finset V := (univ.erase u).erase v
  have hcongrW : ∀ T, T ⊆ W → cliqueTerm R' T = cliqueTerm R T := fun T hT ↦
    cliqueTerm_congr (fun z hz ↦ by
      simp [R', avgPairGraph, (mem_erase.mp (hT hz)).1,
        (mem_erase.mp (mem_erase.mp (hT hz)).2).1]) (fun _ _ _ _ ↦ rfl)
  refine add_lt_add_of_le_of_lt (add_le_add
    (le_of_eq (sum_congr rfl fun S hS ↦ (hcongrW S (mem_powersetCard.mp hS).1).symm))
    (hsingle.trans_eq (sum_congr rfl fun T hT ↦ by
      rw [hcongrW T (mem_powersetCard.mp hT).1, hR'u, hR'v]; rfl))) ?_
  have hWcard : m - 2 ≤ W.card := by
    simp only [W, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
      card_erase_of_mem (mem_univ u), card_univ]; omega
  have havg_gt : R.vWeight u * R.vWeight v < avg * avg := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); dsimp only [avg]; linarith
  refine sum_lt_sum_of_nonempty (powersetCard_nonempty.mpr hWcard) fun T hT ↦ ?_
  have hsub := (mem_powersetCard.mp hT).1; rw [hcongrW T hsub, hR'u, hR'v]
  have hpos : 0 < R.eWeight u v * (∏ z ∈ T, R.eWeight u z * R.eWeight v z) * cliqueTerm R T :=
    mul_pos (mul_pos (hepos u v huv) (prod_pos fun z hz ↦
      mul_pos (hepos u z (mem_erase.mp (mem_erase.mp (hsub hz)).2).1.symm)
        (hepos v z (mem_erase.mp (hsub hz)).1.symm)))
      (cliqueTerm_pos R T (fun z _ ↦ hvpos z) (fun x _ y _ hxy ↦ hepos x y hxy))
  convert mul_lt_mul_of_pos_right havg_gt hpos using 1 <;> (try dsimp only [R', avgPairGraph]) <;>
    ring

end SubsetExpansion

/-! ### 2. The Two-Part Weighted Graph $R(p, P; q, Q)$ -/

/-- The two-part weighted graph $R(p, P; q, Q)$ on $\mathrm{Fin}\,P \oplus \mathrm{Fin}\,Q$:
vertices in the first part have weight $p$, vertices in the second part have weight $q$,
edges within each part have weight $1/2$, and edges between the two parts have weight $1$. -/
noncomputable def twoPartWeightedGraph (P Q : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) : WeightedGraph (Fin P ⊕ Fin Q) where
  vWeight | Sum.inl _ => p | Sum.inr _ => q
  eWeight u v := if u = v then 0 else match u, v with
    | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => 1 / 2
    | _, _ => 1
  vWeight_nonneg := by rintro (_ | _) <;> assumption
  sum_vWeight := by simp [Fintype.sum_sum_type, hsum]
  eWeight_nonneg u v := by split_ifs <;> rcases u with _ | _ <;> rcases v with _ | _ <;> norm_num
  eWeight_le_one u v := by split_ifs <;> rcases u with _ | _ <;> rcases v with _ | _ <;> norm_num
  eWeight_symm u v := by
    by_cases h : u = v
    · simp [h]
    · rcases u with _ | _ <;> rcases v with _ | _ <;> simp [h, Ne.symm h]
  eWeight_self v := by simp

section TwoPartSimp
variable (P Q : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1)

@[simp] lemma twoPartWeightedGraph_vWeight_inl (i : Fin P) :
    (twoPartWeightedGraph P Q p q hp hq hsum).vWeight (Sum.inl i) = p := rfl

@[simp] lemma twoPartWeightedGraph_vWeight_inr (j : Fin Q) :
    (twoPartWeightedGraph P Q p q hp hq hsum).vWeight (Sum.inr j) = q := rfl

@[simp] lemma twoPartWeightedGraph_eWeight_inl_inl (i j : Fin P) :
    (twoPartWeightedGraph P Q p q hp hq hsum).eWeight (Sum.inl i) (Sum.inl j) =
      if i = j then 0 else 1 / 2 := by by_cases h : i = j <;> simp [twoPartWeightedGraph, h]

@[simp] lemma twoPartWeightedGraph_eWeight_inr_inr (i j : Fin Q) :
    (twoPartWeightedGraph P Q p q hp hq hsum).eWeight (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else 1 / 2 := by by_cases h : i = j <;> simp [twoPartWeightedGraph, h]

@[simp] lemma twoPartWeightedGraph_eWeight_inl_inr (i : Fin P) (j : Fin Q) :
    (twoPartWeightedGraph P Q p q hp hq hsum).eWeight (Sum.inl i) (Sum.inr j) = 1 := by
  simp [twoPartWeightedGraph]

@[simp] lemma twoPartWeightedGraph_eWeight_inr_inl (i : Fin Q) (j : Fin P) :
    (twoPartWeightedGraph P Q p q hp hq hsum).eWeight (Sum.inr i) (Sum.inl j) = 1 := by
  simp [twoPartWeightedGraph]

/-- The $> 1/2$ threshold graph of `twoPartWeightedGraph` is bipartite (`Colorable 2`). -/
theorem twoPartWeightedGraph_thresholdGraph_colorable :
    ((twoPartWeightedGraph P Q p q hp hq hsum).thresholdGraph (1 / 2)).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ match v with | Sum.inl _ => 0 | Sum.inr _ => 1) ?_⟩
  rintro (_ | _) (_ | _) huv
  · simp only [WeightedGraph.thresholdGraph_adj, twoPartWeightedGraph_eWeight_inl_inl] at huv
    split_ifs at huv <;> linarith
  · exact Fin.zero_ne_one
  · exact Fin.zero_ne_one.symm
  · simp only [WeightedGraph.thresholdGraph_adj, twoPartWeightedGraph_eWeight_inr_inr] at huv
    split_ifs at huv <;> linarith

end TwoPartSimp

private lemma twoPartWeightedGraph_eWeight_pos {P Q : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) {x y : Fin P ⊕ Fin Q} (hxy : x ≠ y) :
    0 < (twoPartWeightedGraph P Q p q hp hq hsum).eWeight x y := by
  rcases x with i | i <;> rcases y with j | j <;>
    first | (simp; done) | simp [show i ≠ j from fun h ↦ hxy (congrArg _ h)]

private lemma prod_eWeight_twoPart_inl {P Q : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) {i : Fin P} {T : Finset (Fin P ⊕ Fin Q)}
    (hi : Sum.inl i ∉ T) :
    ∏ v ∈ T, (twoPartWeightedGraph P Q p q hp hq hsum).eWeight (Sum.inl i) v =
      (1 / 2 : ℝ) ^ (T.filter (·.isLeft)).card := by
  rw [prod_congr rfl (g := fun v ↦ if v.isLeft then (1 / 2 : ℝ) else 1) fun v hv ↦ by
    rcases v with k | k
    · simp [show i ≠ k from fun h ↦ hi (h ▸ hv)]
    · simp]; simp [prod_ite]

private lemma prod_eWeight_twoPart_inr {P Q : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) {j : Fin Q} {T : Finset (Fin P ⊕ Fin Q)}
    (hj : Sum.inr j ∉ T) :
    ∏ v ∈ T, (twoPartWeightedGraph P Q p q hp hq hsum).eWeight (Sum.inr j) v =
      (1 / 2 : ℝ) ^ (T.filter (·.isRight)).card := by
  rw [prod_congr rfl (g := fun v ↦ if v.isRight then (1 / 2 : ℝ) else 1) fun v hv ↦ by
    rcases v with k | k
    · simp
    · simp [show j ≠ k from fun h ↦ hj (h ▸ hv)]]; simp [prod_ite]

private lemma cliqueTerm_twoPart {P Q : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) (S : Finset (Fin P ⊕ Fin Q)) :
    cliqueTerm (twoPartWeightedGraph P Q p q hp hq hsum) S =
      p ^ (S.filter (·.isLeft)).card * q ^ (S.filter (·.isRight)).card *
        (1 / 2 : ℝ) ^ ((S.filter (·.isLeft)).card.choose 2 +
          (S.filter (·.isRight)).card.choose 2) := by
  induction S using Finset.induction with
  | empty => simp [cliqueTerm, edgeProd]
  | @insert a T ha ih =>
    rw [cliqueTerm_insert _ ha, ih]
    rcases a with i | j
    · rw [prod_eWeight_twoPart_inl hp hq hsum ha, filter_insert, filter_insert]
      simp only [Sum.isLeft_inl, Sum.isRight_inl, ↓reduceIte, Bool.false_eq_true,
        twoPartWeightedGraph_vWeight_inl, card_insert_of_notMem (fun h ↦ ha (mem_filter.mp h).1),
        Nat.choose_succ_succ, Nat.choose_one_right, pow_succ, pow_add]; ring
    · rw [prod_eWeight_twoPart_inr hp hq hsum ha, filter_insert, filter_insert]
      simp only [Sum.isLeft_inr, Sum.isRight_inr, ↓reduceIte, Bool.false_eq_true,
        twoPartWeightedGraph_vWeight_inr, card_insert_of_notMem (fun h ↦ ha (mem_filter.mp h).1),
        Nat.choose_succ_succ, Nat.choose_one_right, pow_succ, pow_add]; ring

private lemma sum_powersetCard_disjSum {P Q : ℕ} (A : Finset (Fin P)) (B : Finset (Fin Q)) :
    ∀ (k : ℕ) (f : ℕ → ℕ → ℝ),
      ∑ S ∈ (A.disjSum B).powersetCard k,
          f (S.filter (·.isLeft)).card (S.filter (·.isRight)).card =
        ∑ x ∈ range (k + 1), (A.card.choose x : ℝ) * (B.card.choose (k - x) : ℝ) * f x (k - x) := by
  induction A using Finset.induction with
  | empty =>
    intro k f
    conv_rhs => rw [card_empty, sum_range_succ', sum_eq_zero (fun _ _ ↦ by simp),
      zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [sum_congr rfl fun S hS ↦ by
        rcases mem_powersetCard.mp hS with ⟨hsub, hcard⟩
        have hR : ∀ v ∈ S, v.isLeft = false ∧ v.isRight = true := fun v hv ↦ by
          rcases v with _ | _
          · exact absurd (hsub hv) (by simp)
          · simp
        rw [filter_eq_empty_iff.mpr (fun v hv ↦ by simp [(hR v hv).1]),
          filter_eq_self.mpr (fun v hv ↦ (hR v hv).2), card_empty, hcard],
      sum_const, card_powersetCard, card_disjSum, card_empty, zero_add, nsmul_eq_mul]
  | @insert a A ha ih =>
    intro k f; cases k with
    | zero => simp [powersetCard_zero]
    | succ k =>
      have ha_not : Sum.inl a ∉ A.disjSum B := by simp [ha]
      have hins : ∀ T ∈ (A.disjSum B).powersetCard k,
          f ((insert (Sum.inl a) T).filter (·.isLeft)).card
            ((insert (Sum.inl a) T).filter (·.isRight)).card =
          f ((T.filter (·.isLeft)).card + 1) (T.filter (·.isRight)).card := fun T hT ↦ by
        have haT : Sum.inl a ∉ T := fun h ↦ ha_not ((mem_powersetCard.mp hT).1 h)
        rw [filter_insert, filter_insert]
        simp [card_insert_of_notMem (fun h ↦ haT (mem_filter.mp h).1)]
      rw [show (insert a A).disjSum B = insert (Sum.inl a) (A.disjSum B) by
            ext v; rcases v with _ | _ <;> simp,
        sum_powersetCard_split_vertex (mem_insert_self _ _) (by omega), erase_insert ha_not,
        Nat.add_sub_cancel, sum_congr rfl hins, ih (k + 1) f, ih k (fun x y ↦ f (x + 1) y),
        card_insert_of_notMem ha]
      conv_lhs => rw [sum_range_succ']
      conv_rhs => rw [sum_range_succ']
      rw [add_comm _ (_ * f 0 _), add_assoc, ← sum_add_distrib, add_comm]
      refine congrArg₂ (· + ·) (sum_congr rfl fun x _ ↦ ?_) (by simp)
      rw [Nat.choose_succ_succ, Nat.cast_add, show k + 1 - (x + 1) = k - x by omega]; ring

private lemma choose_two_add_choose_two_add_mul (x y : ℕ) :
    x.choose 2 + y.choose 2 + x * y = (x + y).choose 2 := by
  have h2 : ∀ n : ℕ, 2 * n.choose 2 + n = n * n := fun n ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n with | zero => rfl | succ n => simp [Nat.mul_succ]
  have := h2 x; have := h2 y; have := h2 (x + y); nlinarith

/-- Exact $K_m$-density formula for the two-part weighted graph $R(p, P; q, Q)$. -/
theorem cliqueDensity_twoPartWeightedGraph (P Q : ℕ) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) (m : ℕ) :
    (twoPartWeightedGraph P Q p q hp hq hsum).cliqueDensity m =
      (m.factorial : ℝ) / (2 : ℝ) ^ (m.choose 2) *
        ∑ x ∈ range (m + 1), (P.choose x : ℝ) * (Q.choose (m - x) : ℝ) *
          p ^ x * q ^ (m - x) * (2 : ℝ) ^ (x * (m - x)) := by
  rw [cliqueDensity_eq_factorial_mul_sum_cliqueTerm,
    show (univ : Finset (Fin P ⊕ Fin Q)) = univ.disjSum univ by ext v; rcases v with _ | _ <;> simp,
    sum_congr rfl fun S _ ↦ cliqueTerm_twoPart hp hq hsum S,
    sum_powersetCard_disjSum _ _ m
      (fun x y ↦ p ^ x * q ^ y * (1 / 2 : ℝ) ^ (x.choose 2 + y.choose 2)),
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  conv_rhs => rw [div_eq_mul_inv, mul_assoc, mul_sum]
  refine congrArg _ (sum_congr rfl fun x hx ↦ ?_)
  have hch : x.choose 2 + (m - x).choose 2 + x * (m - x) = m.choose 2 := by
    simpa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hx))] using
      choose_two_add_choose_two_add_mul x (m - x)
  rw [← hch, one_div, inv_pow, pow_add (2 : ℝ) (x.choose 2 + (m - x).choose 2)]
  field_simp [show (2 : ℝ) ^ (x.choose 2 + (m - x).choose 2) ≠ 0 by positivity,
    show (2 : ℝ) ^ (x * (m - x)) ≠ 0 by positivity]

/-! ### 3. Vertex-Flip Improvement (Lemma `\ref{P3-1}`) -/

private noncomputable def flipVertexGraph {P Q : ℕ} (hP : 1 ≤ P) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) :
    WeightedGraph (Fin P ⊕ Fin Q) :=
  let R := twoPartWeightedGraph P Q p q hp hq hsum; let u : Fin P ⊕ Fin Q := Sum.inl ⟨0, hP⟩
  { vWeight := R.vWeight
    eWeight := fun x y ↦
      if x = y then 0 else if x = u ∨ y = u then 3 / 2 - R.eWeight x y else R.eWeight x y
    vWeight_nonneg := R.vWeight_nonneg
    sum_vWeight := R.sum_vWeight
    eWeight_nonneg := fun x y ↦ by
      split_ifs
      · norm_num
      · linarith [R.eWeight_le_one x y]
      · exact R.eWeight_nonneg x y
    eWeight_le_one := fun x y ↦ by
      split_ifs with h1 _
      · norm_num
      · have hge : 1 / 2 ≤ R.eWeight x y := by
          rcases x with i | i <;> rcases y with j | j <;>
            first
            | (simp [R]; norm_num; done)
            | simp [R, show i ≠ j from fun h ↦ h1 (congrArg _ h)]
        linarith
      · exact R.eWeight_le_one x y
    eWeight_symm := fun x y ↦ by
      by_cases h : x = y <;> simp [h, Ne.symm, or_comm, R.eWeight_symm x y]
    eWeight_self := fun _ ↦ by simp }

private lemma flipVertexGraph_eWeight_of_ne {P Q : ℕ} (hP : 1 ≤ P) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1)
    {x y : Fin P ⊕ Fin Q} (hxy : x ≠ y) :
    (flipVertexGraph hP p q hp hq hsum).eWeight x y =
      if x = Sum.inl ⟨0, hP⟩ ∨ y = Sum.inl ⟨0, hP⟩ then
        3 / 2 - (twoPartWeightedGraph P Q p q hp hq hsum).eWeight x y
      else (twoPartWeightedGraph P Q p q hp hq hsum).eWeight x y := by simp [flipVertexGraph, hxy]

private lemma flipVertexGraph_thresholdGraph_colorable {P Q : ℕ} (hP : 1 ≤ P) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) :
    ((flipVertexGraph hP p q hp hq hsum).thresholdGraph (1 / 2)).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ match v with | Sum.inl i => if i = ⟨0, hP⟩ then 1 else 0 | Sum.inr _ => 1) ?_⟩
  intro x y ⟨hne, hgt⟩; rw [flipVertexGraph_eWeight_of_ne hP hp hq hsum hne] at hgt
  rcases x with i | i <;> rcases y with j | j
  · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
    by_cases hi : i = ⟨0, hP⟩ <;> by_cases hj : j = ⟨0, hP⟩
    · exact absurd (hi.trans hj.symm) hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj, hij] at hgt
  · by_cases hi : i = ⟨0, hP⟩
    · simp [hi] at hgt; linarith
    · simp [hi]
  · by_cases hj : j = ⟨0, hP⟩
    · simp [hj] at hgt; linarith
    · simp [hj]
  · simp [show i ≠ j from fun h ↦ hne (congrArg Sum.inr h)] at hgt

private lemma prod_eWeight_flipVertex {P Q : ℕ} (hP : 1 ≤ P) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) {T : Finset (Fin P ⊕ Fin Q)}
    (hu : Sum.inl ⟨0, hP⟩ ∉ T) :
    ∏ v ∈ T, (flipVertexGraph hP p q hp hq hsum).eWeight (Sum.inl ⟨0, hP⟩) v =
      (1 / 2 : ℝ) ^ (T.filter (·.isRight)).card := by
  rw [prod_congr rfl (g := fun v ↦ if v.isRight then (1 / 2 : ℝ) else 1) fun v hv ↦ by
    have huv : Sum.inl ⟨0, hP⟩ ≠ v := fun h ↦ hu (h ▸ hv)
    rw [flipVertexGraph_eWeight_of_ne hP hp hq hsum huv]
    rcases v with k | k
    · simp [show (⟨0, hP⟩ : Fin P) ≠ k from fun h ↦ huv (congrArg Sum.inl h)]; norm_num
    · simp; norm_num]; simp [prod_ite]

private lemma descFactorial_eq_mul_sub (n y k : ℕ) :
    n.descFactorial (y + k) = n.descFactorial y * (n - y).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
      show n - (y + k) = n - y - k by omega]; ring

private lemma descFactorial_cast_eq_prod (a k : ℕ) :
    (a.descFactorial k : ℝ) = ∏ j ∈ range k, ((a - j : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, Nat.cast_mul, prod_range_succ, ih, mul_comm]

private lemma choose_mul_choose_mul_fact (A B y k : ℕ) :
    (A.choose y : ℝ) * (B.choose (y + k) : ℝ) * (((y + k).factorial : ℝ) * (y.factorial : ℝ)) =
      (A.descFactorial y : ℝ) * (B.descFactorial y : ℝ) * ((B - y).descFactorial k : ℝ) := by
  suffices A.choose y * B.choose (y + k) * ((y + k).factorial * y.factorial) =
      A.descFactorial y * B.descFactorial y * (B - y).descFactorial k by exact_mod_cast this
  rw [show A.choose y * B.choose (y + k) * ((y + k).factorial * y.factorial) =
      (y.factorial * A.choose y) * ((y + k).factorial * B.choose (y + k)) by ring,
    ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose,
    descFactorial_eq_mul_sub B y k]; ring

private lemma twoPartFlip_M_lt {P Q : ℕ} {p q : ℝ}
    (hQ : 1 ≤ Q) (hPQ : Q + 1 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hgt : (Q : ℝ) * q < ((P - 1 : ℕ) : ℝ) * p) {x y : ℕ}
    (hyx : y < x) (hxP : x ≤ P - 1) (hyQ : y ≤ Q) :
    ((P - 1).choose y : ℝ) * (Q.choose x : ℝ) * p ^ (y + 1) * q ^ x <
      ((P - 1).choose x : ℝ) * (Q.choose y : ℝ) * p ^ (x + 1) * q ^ y := by
  by_cases hxQ : x ≤ Q
  · obtain ⟨k, rfl⟩ : ∃ k, x = y + k := ⟨x - y, by omega⟩
    refine lt_of_mul_lt_mul_right (a := ((y + k).factorial : ℝ) * (y.factorial : ℝ)) ?_
      (by positivity)
    rw [show ((P - 1).choose y : ℝ) * (Q.choose (y + k) : ℝ) * p ^ (y + 1) * q ^ (y + k) *
          (((y + k).factorial : ℝ) * (y.factorial : ℝ)) =
          (((P - 1).descFactorial y : ℝ) * (Q.descFactorial y : ℝ) * p ^ (y + 1) * q ^ y) *
            (((Q - y).descFactorial k : ℝ) * q ^ k) by
        rw [pow_add q y k]; linear_combination p ^ (y + 1) * q ^ y * q ^ k *
          choose_mul_choose_mul_fact (P - 1) Q y k,
      show ((P - 1).choose (y + k) : ℝ) * (Q.choose y : ℝ) * p ^ (y + k + 1) * q ^ y *
          (((y + k).factorial : ℝ) * (y.factorial : ℝ)) =
          (((P - 1).descFactorial y : ℝ) * (Q.descFactorial y : ℝ) * p ^ (y + 1) * q ^ y) *
            (((P - 1 - y).descFactorial k : ℝ) * p ^ k) by
        rw [show y + k + 1 = (y + 1) + k by omega, pow_add p (y + 1) k]
        linear_combination p ^ (y + 1) * p ^ k * q ^ y * choose_mul_choose_mul_fact Q (P - 1) y k]
    have := Nat.descFactorial_pos.mpr (show y ≤ P - 1 by omega)
    have := Nat.descFactorial_pos.mpr hyQ
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [descFactorial_cast_eq_prod, descFactorial_cast_eq_prod,
      show q ^ k = ∏ _j ∈ range k, q by simp, show p ^ k = ∏ _j ∈ range k, p by simp,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_range_lt_prod_range (by omega)
      (fun j hj ↦ mul_pos (Nat.cast_pos.mpr (by omega)) hq0) fun j hj ↦ ?_
    have hreal : ((Q - y - j : ℕ) : ℝ) * ((P - 1 : ℕ) : ℝ) ≤
        ((P - 1 - y - j : ℕ) : ℝ) * (Q : ℝ) := by
      exact_mod_cast (show (Q - y - j) * (P - 1) ≤ (P - 1 - y - j) * Q by
        zify [show y ≤ Q by omega, show j ≤ Q - y by omega, show y ≤ P - 1 by omega,
          show j ≤ P - 1 - y by omega, show 1 ≤ P by omega]; nlinarith)
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [mul_lt_mul_of_pos_left hgt (Nat.cast_pos.mpr (by omega : 0 < Q - y - j)),
      mul_le_mul_of_nonneg_right hreal hp0.le]
  · rw [Nat.choose_eq_zero_of_lt (by omega : Q < x), Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    have := Nat.choose_pos hxP; have := Nat.choose_pos hyQ; positivity

private lemma twoPartFlip_M_le {P Q : ℕ} {p q : ℝ}
    (hQ : 1 ≤ Q) (hPQ : Q + 1 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hgt : (Q : ℝ) * q < ((P - 1 : ℕ) : ℝ) * p) {x y : ℕ} (hyx : y ≤ x) :
    ((P - 1).choose y : ℝ) * (Q.choose x : ℝ) * p ^ (y + 1) * q ^ x ≤
      ((P - 1).choose x : ℝ) * (Q.choose y : ℝ) * p ^ (x + 1) * q ^ y := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact le_rfl
  · by_cases h : x ≤ P - 1 ∧ y ≤ Q
    · exact (twoPartFlip_M_lt hQ hPQ hp0 hq0 hgt hlt h.1 h.2).le
    · rw [Nat.choose_eq_zero_of_lt (by omega : Q < x), Nat.cast_zero, mul_zero, zero_mul, zero_mul]
      positivity

private lemma flipVertexGraph_diff_eq {P Q : ℕ} {p q : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1)
    {m : ℕ} (hm : 2 ≤ m) :
    2 * ((flipVertexGraph hP p q hp hq hsum).cliqueDensity m -
      (twoPartWeightedGraph P Q p q hp hq hsum).cliqueDensity m) =
      (m.factorial : ℝ) * ∑ x ∈ range m,
        (1 / 2 : ℝ) ^ (x.choose 2 + (m - 1 - x).choose 2) *
          (((P - 1).choose x : ℝ) * (Q.choose (m - 1 - x) : ℝ) * p ^ (x + 1) * q ^ (m - 1 - x) -
            ((P - 1).choose (m - 1 - x) : ℝ) * (Q.choose x : ℝ) * p ^ (m - 1 - x + 1) * q ^ x) *
          ((1 / 2 : ℝ) ^ (m - 1 - x) - (1 / 2 : ℝ) ^ x) := by
  let R := twoPartWeightedGraph P Q p q hp hq hsum; let R₁ := flipVertexGraph hP p q hp hq hsum
  let u₀ : Fin P := ⟨0, hP⟩; let u : Fin P ⊕ Fin Q := Sum.inl u₀
  rw [cliqueDensity_eq_factorial_mul_sum_cliqueTerm R m,
    cliqueDensity_eq_factorial_mul_sum_cliqueTerm R₁ m,
    sum_cliqueTerm_split_vertex R u (by omega), sum_cliqueTerm_split_vertex R₁ u (by omega)]
  have hcongr : ∀ T, T ⊆ univ.erase u → cliqueTerm R₁ T = cliqueTerm R T := fun T hT ↦
    cliqueTerm_congr (fun _ _ ↦ rfl) fun x hx y hy ↦ by
      by_cases hxy : x = y
      · subst hxy; simp [WeightedGraph.eWeight_self]
      rw [flipVertexGraph_eWeight_of_ne hP hp hq hsum hxy]
      simp [R, u, u₀, (mem_erase.mp (hT hx)).1, (mem_erase.mp (hT hy)).1]
  rw [sum_congr rfl fun S hS ↦ hcongr S (mem_powersetCard.mp hS).1,
    ← mul_sub, add_sub_add_left_eq_sub, ← sum_sub_distrib, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc,
    sum_congr rfl (g := fun T ↦
      p ^ ((T.filter (·.isLeft)).card + 1) * q ^ (T.filter (·.isRight)).card *
        (1 / 2 : ℝ) ^ ((T.filter (·.isLeft)).card.choose 2 +
          (T.filter (·.isRight)).card.choose 2) *
        ((1 / 2 : ℝ) ^ (T.filter (·.isRight)).card -
          (1 / 2 : ℝ) ^ (T.filter (·.isLeft)).card)) fun T hT ↦ by
      have huT : u ∉ T := fun h ↦ notMem_erase u _ ((mem_powersetCard.mp hT).1 h)
      rw [hcongr T (mem_powersetCard.mp hT).1, prod_eWeight_flipVertex hP hp hq hsum huT,
        prod_eWeight_twoPart_inl hp hq hsum huT, cliqueTerm_twoPart hp hq hsum T,
        show R₁.vWeight u = p from rfl, show R.vWeight u = p from rfl, pow_succ]; ring,
    show (univ : Finset (Fin P ⊕ Fin Q)).erase u = (univ.erase u₀).disjSum univ by
      ext v; rcases v with i | j <;> simp [u, u₀],
    sum_powersetCard_disjSum _ _ (m - 1)
      (fun x y ↦ p ^ (x + 1) * q ^ y * (1 / 2 : ℝ) ^ (x.choose 2 + y.choose 2) *
        ((1 / 2 : ℝ) ^ y - (1 / 2 : ℝ) ^ x)),
    show m - 1 + 1 = m by omega, card_erase_of_mem (mem_univ u₀),
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, two_mul_sum_range_reflect]
  refine congrArg _ (sum_congr rfl fun x hx ↦ ?_); have := mem_range.mp hx
  rw [show m - 1 - (m - 1 - x) = x by omega, add_comm ((m - 1 - x).choose 2)]; ring

private lemma flipVertexGraph_term_nonneg {P Q : ℕ} {p q : ℝ}
    (hQ : 1 ≤ Q) (hPQ : Q + 1 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hgt : (Q : ℝ) * q < ((P - 1 : ℕ) : ℝ) * p) (m x : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ (x.choose 2 + (m - 1 - x).choose 2) *
      (((P - 1).choose x : ℝ) * (Q.choose (m - 1 - x) : ℝ) * p ^ (x + 1) * q ^ (m - 1 - x) -
        ((P - 1).choose (m - 1 - x) : ℝ) * (Q.choose x : ℝ) * p ^ (m - 1 - x + 1) * q ^ x) *
      ((1 / 2 : ℝ) ^ (m - 1 - x) - (1 / 2 : ℝ) ^ x) := by
  have hF : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (x.choose 2 + (m - 1 - x).choose 2) := by positivity
  rcases le_total (m - 1 - x) x with hle | hle
  · exact mul_nonneg (mul_nonneg hF (sub_nonneg.mpr (twoPartFlip_M_le hQ hPQ hp0 hq0 hgt hle)))
      (sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle))
  · rw [mul_assoc]; exact mul_nonneg hF (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (twoPartFlip_M_le hQ hPQ hp0 hq0 hgt hle))
      (sub_nonpos.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)))

/-- **Vertex-flip improvement**: if $P \ge Q + 1$ and $(P - 1) p > Q q$ with $p, q > 0$ and
$Pp + Qq = 1$, then there exists a weighted graph $R'$ on $\mathrm{Fin}\,P \oplus \mathrm{Fin}\,Q$
whose $> 1/2$ threshold graph is bipartite and which has strictly larger $K_m$-density than
$R(p, P; q, Q)$ for every $2 \le m \le P + Q$. -/
theorem exists_twoPart_flip_strict_gt {P Q : ℕ} {p q : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hp0 : 0 < p) (hq0 : 0 < q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) (hPQ : Q + 1 ≤ P)
    (hgt : (Q : ℝ) * q < ((P - 1 : ℕ) : ℝ) * p) :
    ∃ R' : WeightedGraph (Fin P ⊕ Fin Q),
      (R'.thresholdGraph (1 / 2)).Colorable 2 ∧
      ∀ m, 2 ≤ m → m ≤ P + Q →
        (twoPartWeightedGraph P Q p q hp0.le hq0.le hsum).cliqueDensity m < R'.cliqueDensity m := by
  let R := twoPartWeightedGraph P Q p q hp0.le hq0.le hsum
  let R₁ := flipVertexGraph hP p q hp0.le hq0.le hsum
  have hcol₁ := flipVertexGraph_thresholdGraph_colorable hP p q hp0.le hq0.le hsum
  by_cases hP2 : Q + 2 ≤ P
  · refine ⟨R₁, hcol₁, fun m hm₁ hm₂ ↦ ?_⟩
    have := flipVertexGraph_diff_eq hP hp0.le hq0.le hsum hm₁
    let x₀ : ℕ := min (P - 1) (m - 1); have hx₀_gt : m - 1 - x₀ < x₀ := by omega
    have hsum_pos := sum_pos' (s := range m)
      (fun x _ ↦ flipVertexGraph_term_nonneg hQ hPQ hp0 hq0 hgt m x)
      ⟨x₀, mem_range.mpr (by omega), mul_pos (mul_pos (by positivity)
        (sub_pos.mpr (twoPartFlip_M_lt hQ hPQ hp0 hq0 hgt hx₀_gt (min_le_left _ _) (by omega))))
        (sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hx₀_gt))⟩
    nlinarith [mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) hsum_pos]
  · have hpq_ne : p ≠ q := fun h ↦ by rw [show P - 1 = Q by omega, h] at hgt; exact lt_irrefl _ hgt
    let u : Fin P ⊕ Fin Q := Sum.inl ⟨0, hP⟩; let v : Fin P ⊕ Fin Q := Sum.inr ⟨0, hQ⟩
    have huv : u ≠ v := by simp [u, v]
    have htwin : ∀ z, z ≠ u → z ≠ v → R₁.eWeight u z = R₁.eWeight v z := fun z hzu hzv ↦ by
      rw [flipVertexGraph_eWeight_of_ne hP hp0.le hq0.le hsum hzu.symm,
        flipVertexGraph_eWeight_of_ne hP hp0.le hq0.le hsum hzv.symm]
      rcases z with i | j
      · simp [u, v, show (⟨0, hP⟩ : Fin P) ≠ i from fun h ↦ hzu (congrArg Sum.inl h.symm),
          show i ≠ ⟨0, hP⟩ from fun h ↦ hzu (congrArg Sum.inl h)]; norm_num
      · simp [u, v, show (⟨0, hQ⟩ : Fin Q) ≠ j from fun h ↦ hzv (congrArg Sum.inr h.symm)]; norm_num
    refine ⟨avgPairGraph R₁ huv, hcol₁, fun m hm₁ hm₂ ↦ ?_⟩
    have hle₁ : R.cliqueDensity m ≤ R₁.cliqueDensity m := by
      have := flipVertexGraph_diff_eq hP hp0.le hq0.le hsum hm₁
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)
        (sum_nonneg (s := range m) fun x _ ↦ flipVertexGraph_term_nonneg hQ hPQ hp0 hq0 hgt m x)]
    refine hle₁.trans_lt (cliqueDensity_lt_avgPairGraph R₁ huv (by rintro (_ | _) <;> assumption)
      (fun x y hxy ↦ by
        rw [flipVertexGraph_eWeight_of_ne hP hp0.le hq0.le hsum hxy]; split_ifs
        · linarith [R.eWeight_le_one x y]
        · exact twoPartWeightedGraph_eWeight_pos hp0.le hq0.le hsum hxy)
      hpq_ne hm₁ (by simpa [Fintype.card_sum, Fintype.card_fin] using hm₂) (le_of_eq ?_))
    refine sum_congr rfl fun T hT ↦ ?_; have hsub := (mem_powersetCard.mp hT).1
    rw [← prod_congr rfl fun z hz ↦ htwin z
      (mem_erase.mp (mem_erase.mp (hsub hz)).2).1 (mem_erase.mp (hsub hz)).1]; ring

/-! ### 4. Positive Basis Expansion (Lemma `\ref{P3-2a}`) -/

/-- The auxiliary quantity $N_{m, r}(p, P; q, Q)$ counting weighted $m$-cliques in $R(p, P; q, Q)$
with $r$ labeled vertices chosen in each part. -/
def twoPartBasis (m r P Q : ℕ) (p q : ℝ) : ℝ :=
  ∑ x ∈ Icc r (m - r), (P.choose x : ℝ) * p ^ x * (Q.choose (m - x) : ℝ) * q ^ (m - x) *
    (x.descFactorial r : ℝ) * ((m - x).descFactorial r : ℝ)

lemma twoPartBasis_nonneg (m r P Q : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ twoPartBasis m r P Q p q := sum_nonneg fun _ _ ↦ by positivity

private lemma choose_mul_descFactorial_eq (n x r : ℕ) (hrx : r ≤ x) :
    n.choose x * x.descFactorial r = n.descFactorial r * (n - r).choose (x - r) := by
  have h := Nat.choose_mul (n := n) (k := x) (s := r) hrx
  rw [Nat.descFactorial_eq_factorial_mul_choose x r, Nat.descFactorial_eq_factorial_mul_choose n r]
  linear_combination r.factorial * h

/-- Factored form of $N_{m, r}(p, P; q, Q)$ separating the $r$-vertex prefactors from the
elementary symmetric sum of degree $m - 2r$. -/
theorem twoPartBasis_eq_mul_sum {m r : ℕ} (hr : 2 * r ≤ m) (P Q : ℕ) (p q : ℝ) :
    twoPartBasis m r P Q p q =
      (P.descFactorial r : ℝ) * p ^ r * ((Q.descFactorial r : ℝ) * q ^ r) *
        ∑ k ∈ range (m - 2 * r + 1), ((P - r).choose k : ℝ) * p ^ k *
          ((Q - r).choose (m - 2 * r - k) : ℝ) * q ^ (m - 2 * r - k) := by
  unfold twoPartBasis; rw [mul_sum]
  refine sum_bij (fun x _ ↦ x - r)
    (fun _ hx ↦ mem_range.mpr (by rcases mem_Icc.mp hx with ⟨_, _⟩; omega))
    (fun _ hx₁ _ hx₂ _ ↦ by have := (mem_Icc.mp hx₁).1; have := (mem_Icc.mp hx₂).1; omega)
    (fun k hk ↦ ⟨r + k, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩, by omega⟩)
    fun x hx ↦ ?_
  rcases mem_Icc.mp hx with ⟨hlo, hhi⟩
  have hA : (P.choose x : ℝ) * (x.descFactorial r : ℝ) =
      (P.descFactorial r : ℝ) * ((P - r).choose (x - r) : ℝ) := by
    exact_mod_cast choose_mul_descFactorial_eq P x r hlo
  have hB : (Q.choose (m - x) : ℝ) * ((m - x).descFactorial r : ℝ) =
      (Q.descFactorial r : ℝ) * ((Q - r).choose (m - 2 * r - (x - r)) : ℝ) := by
    rw [show m - 2 * r - (x - r) = m - x - r by omega]
    exact_mod_cast choose_mul_descFactorial_eq Q (m - x) r (by omega)
  rw [show p ^ x = p ^ r * p ^ (x - r) by rw [← pow_add, Nat.add_sub_of_le hlo],
    show q ^ (m - x) = q ^ r * q ^ (m - 2 * r - (x - r)) by
      rw [← pow_add, show r + (m - 2 * r - (x - r)) = m - x by omega]]
  linear_combination p ^ r * p ^ (x - r) * (Q.choose (m - x) : ℝ) * q ^ r *
      q ^ (m - 2 * r - (x - r)) * ((m - x).descFactorial r : ℝ) * hA +
    (P.descFactorial r : ℝ) * ((P - r).choose (x - r) : ℝ) * p ^ r * p ^ (x - r) *
      q ^ r * q ^ (m - 2 * r - (x - r)) * hB

private noncomputable def twoPartCoeff (m : ℕ) : ℕ → ℝ
  | r => ((m.factorial : ℝ) / (2 : ℝ) ^ (m.choose 2) * (2 : ℝ) ^ (r * (m - r)) -
      ∑ i : Fin r, twoPartCoeff m i.val * (r.descFactorial i.val : ℝ) *
        ((m - r).descFactorial i.val : ℝ)) /
      ((r.descFactorial r : ℝ) * ((m - r).descFactorial r : ℝ))

private lemma twoPartCoeff_sum_eq {m r : ℕ} (hr : r ≤ m / 2) :
    ∑ i ∈ range (r + 1),
      twoPartCoeff m i * (r.descFactorial i : ℝ) * ((m - r).descFactorial i : ℝ) =
      (m.factorial : ℝ) / (2 : ℝ) ^ (m.choose 2) * (2 : ℝ) ^ (r * (m - r)) := by
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have hden : (0 : ℝ) < (r.descFactorial r : ℝ) * ((m - r).descFactorial r : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl))
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega)))
  conv_lhs => arg 2; arg 1; arg 1; rw [twoPartCoeff]
  rw [mul_assoc, div_mul_cancel₀ _ hden.ne']; ring

private lemma twoPartCoeff_step_ineq {m r i : ℕ} (hr : r ≤ m / 2) (hir : i < r) :
    (r.descFactorial i : ℝ) * ((m - r).descFactorial i : ℝ) <
      (2 : ℝ) ^ (m - 2 * r + 1) *
        (((r - 1).descFactorial i : ℝ) * ((m - r + 1).descFactorial i : ℝ)) := by
  suffices r.descFactorial i * (m - r).descFactorial i <
      2 ^ (m - 2 * r + 1) * ((r - 1).descFactorial i * (m - r + 1).descFactorial i) by
    exact_mod_cast this
  refine Nat.lt_of_mul_lt_mul_right (a := r * (m - r + 1 - i)) ?_
  have hA : (r - 1).descFactorial i * r = r.descFactorial i * (r - i) := by
    have : r.descFactorial (i + 1) = r * (r - 1).descFactorial i := by
      cases r with | zero => omega | succ r' => exact Nat.succ_descFactorial_succ r' i
    linarith [Nat.descFactorial_succ r i]
  have hB : (m - r + 1).descFactorial i * (m - r + 1 - i) =
      (m - r).descFactorial i * (m - r + 1) := by
    linarith [Nat.succ_descFactorial_succ (m - r) i, Nat.descFactorial_succ (m - r + 1) i]
  set d := m - 2 * r + 1; set k := r - i
  rw [show 2 ^ d * ((r - 1).descFactorial i * (m - r + 1).descFactorial i) *
      (r * (m - r + 1 - i)) = (r.descFactorial i * (m - r).descFactorial i) *
        (2 ^ d * k * (m - r + 1)) by
      linear_combination 2 ^ d * (m - r + 1).descFactorial i * (m - r + 1 - i) * hA +
        2 ^ d * r.descFactorial i * k * hB]
  refine Nat.mul_lt_mul_of_pos_left ?_
    (Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega)) (Nat.descFactorial_pos.mpr (by omega)))
  rw [show m - r + 1 - i = d + k by omega]
  nlinarith [Nat.mul_lt_mul_of_pos_right (show r < m - r + 1 by omega) (show 0 < d + k by omega),
    Nat.mul_le_mul_left (m - r + 1) (show d + k ≤ 2 ^ d * k by
      nlinarith [Nat.mul_le_mul_right k (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := d))),
        show 1 ≤ k by omega])]

private lemma twoPartCoeff_pos {m : ℕ} (hm : 1 ≤ m) :
    ∀ r, r ≤ m / 2 → 0 < twoPartCoeff m r := by
  intro r; induction r using Nat.strong_induction_on with | ind r ih =>
    intro hr; rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have h0 := twoPartCoeff_sum_eq (m := m) (r := 0) (Nat.zero_le _)
      rw [sum_range_one] at h0
      simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, zero_mul, pow_zero] at h0
      rw [h0]; have := Nat.factorial_pos m; positivity
    · have hsum_r := twoPartCoeff_sum_eq (m := m) hr
      have hsum_prev := twoPartCoeff_sum_eq (m := m) (r := r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega, show m - (r - 1) = m - r + 1 by omega] at hsum_prev
      have hexp : r * (m - r) = (r - 1) * (m - r + 1) + (m - 2 * r + 1) := by
        zify [show r ≤ m by omega, show 1 ≤ r by omega, show 2 * r ≤ m by omega]; ring
      rw [hexp, pow_add, ← mul_assoc, ← hsum_prev, sum_range_succ, sum_mul] at hsum_r
      have hlt : ∑ i ∈ range r,
          twoPartCoeff m i * (r.descFactorial i : ℝ) * ((m - r).descFactorial i : ℝ) <
          ∑ i ∈ range r, twoPartCoeff m i * ((r - 1).descFactorial i : ℝ) *
            ((m - r + 1).descFactorial i : ℝ) * (2 : ℝ) ^ (m - 2 * r + 1) :=
        sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hrpos⟩ fun i hi ↦ by
          have hir := mem_range.mp hi
          linarith [mul_lt_mul_of_pos_left (twoPartCoeff_step_ineq hr hir) (ih i hir (by omega))]
      have hden : (0 : ℝ) < (r.descFactorial r : ℝ) * ((m - r).descFactorial r : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl))
          (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega)))
      exact pos_of_mul_pos_left (by linarith :
        0 < twoPartCoeff m r * ((r.descFactorial r : ℝ) * ((m - r).descFactorial r : ℝ))) hden.le

/-- **Positive basis expansion**: for every $m \ge 1$, there exist strictly positive constants
$c_0, \dots, c_{\lfloor m / 2 \rfloor} > 0$ depending only on $m$ such that
$d_{K_m}(R(p, P; q, Q)) = \sum_{r = 0}^{\lfloor m / 2 \rfloor} c_r N_{m, r}(p, P; q, Q)$
for all valid parameters $P, Q, p, q$. -/
theorem exists_pos_coeffs_cliqueDensity_twoPart {m : ℕ} (hm : 1 ≤ m) :
    ∃ c : Fin (m / 2 + 1) → ℝ, (∀ r, 0 < c r) ∧
      ∀ (P Q : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
        (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1),
        (twoPartWeightedGraph P Q p q hp hq hsum).cliqueDensity m =
          ∑ r : Fin (m / 2 + 1), c r * twoPartBasis m r.val P Q p q := by
  refine ⟨fun r ↦ twoPartCoeff m r.val,
    fun r ↦ twoPartCoeff_pos hm r.val (Nat.lt_succ_iff.mp r.isLt), fun P Q p q hp hq hsum ↦ ?_⟩
  rw [cliqueDensity_twoPartWeightedGraph, mul_sum, sum_congr rfl (g := fun x ↦
    ∑ r : Fin (m / 2 + 1), twoPartCoeff m r.val * ((P.choose x : ℝ) * p ^ x *
      (Q.choose (m - x) : ℝ) * q ^ (m - x) *
      (x.descFactorial r.val : ℝ) * ((m - x).descFactorial r.val : ℝ))) fun x hx ↦ by
    have hxm : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx); let t : ℕ := min x (m - x)
    have ht : x * (m - x) = t * (m - t) ∧ ∀ i, (x.descFactorial i : ℝ) *
        ((m - x).descFactorial i : ℝ) =
        (t.descFactorial i : ℝ) * ((m - t).descFactorial i : ℝ) := by
      by_cases hle : x ≤ m - x
      · simp [t, min_eq_left hle]
      · rw [show t = m - x from min_eq_right (by omega), show m - (m - x) = x by omega]
        exact ⟨mul_comm _ _, fun _ ↦ mul_comm _ _⟩
    have hsum_full : ∑ r : Fin (m / 2 + 1),
        twoPartCoeff m r.val * (x.descFactorial r.val : ℝ) * ((m - x).descFactorial r.val : ℝ) =
        (m.factorial : ℝ) / (2 : ℝ) ^ (m.choose 2) * (2 : ℝ) ^ (x * (m - x)) := by
      rw [Fin.sum_univ_eq_sum_range (f := fun i ↦
          twoPartCoeff m i * (x.descFactorial i : ℝ) * ((m - x).descFactorial i : ℝ)),
        ht.1, ← twoPartCoeff_sum_eq (m := m) (r := t) (by omega)]
      symm; refine (sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← ht.2 i, ← mul_assoc]).trans
        (sum_subset (range_mono (by omega)) fun i _ hnot ↦ ?_)
      rw [mem_range] at hnot
      by_cases hxi : x < i
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hxi]; simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m - x < i)]; simp
    rw [show (m.factorial : ℝ) / (2 : ℝ) ^ (m.choose 2) * ((P.choose x : ℝ) *
          (Q.choose (m - x) : ℝ) * p ^ x * q ^ (m - x) * (2 : ℝ) ^ (x * (m - x))) =
        ((P.choose x : ℝ) * p ^ x * (Q.choose (m - x) : ℝ) * q ^ (m - x)) *
          ((m.factorial : ℝ) / (2 : ℝ) ^ (m.choose 2) * (2 : ℝ) ^ (x * (m - x))) by ring,
      ← hsum_full, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_; unfold twoPartBasis; rw [mul_sum]; symm
  refine sum_subset (fun x hx ↦ mem_range.mpr (by rcases mem_Icc.mp hx with ⟨_, _⟩; omega))
    fun x hx hnot ↦ ?_
  have hxm : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx); rw [mem_Icc] at hnot
  by_cases hlt : x < r.val
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m - x < r.val)]; simp

/-! ### 5. Part-Shifting Improvement (Lemma `\ref{P3-2}`) -/

lemma twoPartShift_p'_pos {P Q : ℕ} {p : ℝ} (hPQ : Q + 2 ≤ P) (hp0 : 0 < p) :
    0 < (P : ℝ) * p / ((P - 1 : ℕ) : ℝ) :=
  div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hp0) (Nat.cast_pos.mpr (by omega))

lemma twoPartShift_q'_pos {Q : ℕ} {q : ℝ} (hQ : 1 ≤ Q) (hq0 : 0 < q) :
    0 < (Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ) :=
  div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hq0) (Nat.cast_pos.mpr (by omega))

lemma twoPartShift_sum_eq {P Q : ℕ} {p q : ℝ} (hPQ : Q + 2 ≤ P)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) :
    ((P - 1 : ℕ) : ℝ) * ((P : ℝ) * p / ((P - 1 : ℕ) : ℝ)) +
      ((Q + 1 : ℕ) : ℝ) * ((Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ)) = 1 := by
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), hsum]

/-- Falling-product improvement under part shifting: for $P \ge Q + 2$ and $0 < r \le Q$,
$(1 - r/P)(1 - r/Q) < (1 - r/(P - 1))(1 - r/(Q + 1))$. -/
theorem twoPartShift_factor_lt {P Q r : ℕ} (hQ : 1 ≤ Q) (hPQ : Q + 2 ≤ P)
    (hr0 : 0 < r) (hrQ : r ≤ Q) :
    (1 - (r : ℝ) / (P : ℝ)) * (1 - (r : ℝ) / (Q : ℝ)) <
      (1 - (r : ℝ) / ((P - 1 : ℕ) : ℝ)) * (1 - (r : ℝ) / ((Q + 1 : ℕ) : ℝ)) := by
  have hPQr : (Q : ℝ) + 2 ≤ P := by exact_mod_cast hPQ
  have hrQr : (r : ℝ) ≤ Q := Nat.cast_le.mpr hrQ
  rw [← sub_pos, show (1 - (r : ℝ) / ((P - 1 : ℕ) : ℝ)) * (1 - (r : ℝ) / ((Q + 1 : ℕ) : ℝ)) -
      (1 - (r : ℝ) / P) * (1 - (r : ℝ) / Q) = (r : ℝ) * ((P : ℝ) + Q - r) * ((P : ℝ) - Q - 1) /
        ((P : ℝ) * Q * ((P - 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ)) by
    field_simp [Nat.cast_ne_zero.mpr (by omega : P ≠ 0), Nat.cast_ne_zero.mpr (by omega : Q ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : P - 1 ≠ 0), Nat.cast_ne_zero.mpr (by omega : Q + 1 ≠ 0)]
    rw [Nat.cast_sub (by omega : 1 ≤ P)]; push_cast; ring]
  exact div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hr0) (by linarith)) (by linarith))
    (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega)))

/-- Weight ordering under part shifting: under $P \ge Q + 2$ and $(P - 1) p \le Q q$, the shifted
weights $p' = Pp/(P - 1)$ and $q' = Qq/(Q + 1)$ satisfy
$p \le \min(p', q') \le \max(p', q') < q$ (with $p < p'$). -/
theorem twoPartShift_bounds {P Q : ℕ} {p q : ℝ} (hQ : 1 ≤ Q) (hPQ : Q + 2 ≤ P)
    (hp0 : 0 < p) (hq0 : 0 < q) (hle : ((P - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * q) :
    let p' := (P : ℝ) * p / ((P - 1 : ℕ) : ℝ); let q' := (Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ)
    p < p' ∧ p ≤ min p' q' ∧ min p' q' ≤ max p' q' ∧ max p' q' < q := by
  intro p' q'
  have hP' : (0 : ℝ) < (P - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hQ' : (0 : ℝ) < (Q + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hPsub : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hQadd : ((Q + 1 : ℕ) : ℝ) = (Q : ℝ) + 1 := by push_cast; ring
  have hPQr : (Q : ℝ) + 2 ≤ P := by exact_mod_cast hPQ
  have hp_lt_p' : p < p' := by rw [lt_div_iff₀ hP', hPsub]; linarith
  refine ⟨hp_lt_p', le_min hp_lt_p'.le (by rw [le_div_iff₀ hQ', hQadd]; nlinarith [hPsub ▸ hle]),
    min_le_max, max_lt ?_ (by rw [div_lt_iff₀ hQ', hQadd]; linarith)⟩
  rw [div_lt_iff₀ hP']; have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) P)
  nlinarith [mul_lt_mul_of_pos_right (show (P : ℝ) * Q < ((P - 1 : ℕ) : ℝ) * ((P - 1 : ℕ) : ℝ)
    by rw [hPsub]; nlinarith) hq0]

/-- Residual weight-sum increase under part shifting: for $0 < r \le Q$,
$(P - r) p + (Q - r) q < (P - 1 - r) p' + (Q + 1 - r) q'$. -/
theorem twoPartShift_rem_sum_lt {P Q r : ℕ} {p q : ℝ} (hQ : 1 ≤ Q) (hPQ : Q + 2 ≤ P)
    (hp0 : 0 < p) (hq0 : 0 < q) (hle : ((P - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * q)
    (hr0 : 0 < r) (hrQ : r ≤ Q) :
    let p' := (P : ℝ) * p / ((P - 1 : ℕ) : ℝ); let q' := (Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ)
    ((P - r : ℕ) : ℝ) * p + ((Q - r : ℕ) : ℝ) * q <
      ((P - 1 - r : ℕ) : ℝ) * p' + ((Q + 1 - r : ℕ) : ℝ) * q' := by
  intro p' q'
  have hP' : (0 : ℝ) < (P - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hQ' : (0 : ℝ) < (Q + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hPsub : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hQadd : ((Q + 1 : ℕ) : ℝ) = (Q : ℝ) + 1 := by push_cast; ring
  have hPQr : (Q : ℝ) + 2 ≤ P := by exact_mod_cast hPQ
  have hp_lt_q : p < q := by
    have : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega); nlinarith [hPsub ▸ hle]
  rw [← sub_pos, show ((P - 1 - r : ℕ) : ℝ) * p' + ((Q + 1 - r : ℕ) : ℝ) * q' -
      (((P - r : ℕ) : ℝ) * p + ((Q - r : ℕ) : ℝ) * q) = (r : ℝ) * (p + q - p' - q') by
    rw [Nat.cast_sub (by omega : r ≤ P - 1), Nat.cast_sub (by omega : r ≤ Q + 1),
      Nat.cast_sub (by omega : r ≤ P), Nat.cast_sub hrQ]
    linarith [mul_div_cancel₀ ((P : ℝ) * p) hP'.ne', mul_div_cancel₀ ((Q : ℝ) * q) hQ'.ne']]
  refine mul_pos (Nat.cast_pos.mpr hr0) ?_
  rw [show p + q - p' - q' = q / ((Q + 1 : ℕ) : ℝ) - p / ((P - 1 : ℕ) : ℝ) by
      dsimp only [p', q']; field_simp [hP'.ne', hQ'.ne']; rw [hPsub, hQadd]; ring,
    sub_pos, div_lt_div_iff₀ hP' hQ', hPsub, hQadd]; nlinarith

private lemma esymmSum_union_disjoint {ι : Type*} [DecidableEq ι]
    {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂) (d : ℕ) (x : ι → ℝ) :
    (s₁ ∪ s₂).esymmSum d x = ∑ j ∈ range (d + 1), s₁.esymmSum j x * s₂.esymmSum (d - j) x := by
  induction s₁ using Finset.induction generalizing d with
  | empty =>
    rw [empty_union, sum_range_succ', sum_eq_zero (fun _ _ ↦ by
      rw [esymmSum_of_gt (∅ : Finset ι) (by simp), zero_mul]),
      zero_add, esymmSum_zero, one_mul, Nat.sub_zero]
  | @insert a s₁ ha ih =>
    have hdisj' := hdisj.mono_left (subset_insert a s₁)
    have ha₂ : a ∉ s₂ := disjoint_left.mp hdisj (mem_insert_self a s₁)
    cases d with
    | zero => simp
    | succ d =>
      rw [insert_union, esymmSum_insert (by simp [ha, ha₂]), ih hdisj' (d + 1), ih hdisj' d,
        mul_sum]
      conv_lhs => rw [sum_range_succ']
      conv_rhs => rw [sum_range_succ']
      rw [add_comm _ (s₁.esymmSum 0 x * _), add_assoc, ← sum_add_distrib, add_comm]
      refine congrArg₂ (· + ·) (sum_congr rfl fun j _ ↦ ?_) (by simp)
      rw [esymmSum_insert ha, show d + 1 - (j + 1) = d - j by omega]; ring

private lemma card_filter_lt_fin {N k : ℕ} (hk : k ≤ N) :
    (univ.filter (fun i : Fin N ↦ i.val < k)).card = k := by
  conv_rhs => rw [← card_fin k]
  refine card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)

private lemma esymmSum_twoBlock_fin {N k : ℕ} (hk : k ≤ N) (d : ℕ) (a b : ℝ) :
    (univ : Finset (Fin N)).esymmSum d (fun i ↦ if i.val < k then a else b) =
      ∑ j ∈ range (d + 1),
        (k.choose j : ℝ) * a ^ j * ((N - k).choose (d - j) : ℝ) * b ^ (d - j) := by
  let s₁ : Finset (Fin N) := univ.filter (fun i ↦ i.val < k)
  rw [← union_compl s₁, esymmSum_union_disjoint disjoint_compl_right]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [esymmSum_congr s₁ j (y := fun _ ↦ a) (fun i hi ↦ by simp [(mem_filter.mp hi).2]),
    esymmSum_congr s₁ᶜ (d - j) (y := fun _ ↦ b) (fun i hi ↦ by
      simp [show ¬ i.val < k by simpa [s₁] using hi]),
    esymmSum_const, esymmSum_const, card_compl, Fintype.card_fin, card_filter_lt_fin hk]; ring

private lemma esymmSum_twoBlock_sorted {N n₁' n₂' : ℕ} (hN : N = n₁' + n₂') (d : ℕ) (a b : ℝ) :
    let k := if a ≤ b then n₁' else n₂'
    (univ : Finset (Fin N)).esymmSum d (fun i ↦ if i.val < k then min a b else max a b) =
      ∑ j ∈ range (d + 1), (n₁'.choose j : ℝ) * a ^ j * (n₂'.choose (d - j) : ℝ) * b ^ (d - j) := by
  intro k; rw [esymmSum_twoBlock_fin (by dsimp only [k]; split_ifs <;> omega)]
  by_cases hab : a ≤ b
  · rw [show k = n₁' by simp [k, hab], show N - n₁' = n₂' by omega,
      min_eq_left hab, max_eq_right hab]
  · rw [show k = n₂' by simp [k, hab], show N - n₂' = n₁' by omega,
      min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab), ← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_; have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show d + 1 - 1 - j = d - j by omega, show d - (d - j) = j by omega]; ring

private lemma esymmSum_twoBlock_of_eq_left {N k d : ℕ} {pMinus pPlus : ℝ}
    (hpM : 0 < pMinus) (hk_lt_N : k < N) {Y : Fin N → ℝ}
    (hYnn : ∀ i : Fin N, 0 ≤ Y i) (hYeq : ∀ i : Fin N, i.val < k → Y i = pMinus)
    (hsum_le : ∑ i : Fin N, Y i ≤ ∑ i : Fin N, (if i.val < k then pMinus else pPlus)) :
    (univ : Finset (Fin N)).esymmSum d Y ≤
      (univ : Finset (Fin N)).esymmSum d (fun i ↦ if i.val < k then pMinus else pPlus) ∧
    (2 ≤ d → d ≤ N → 2 ≤ N - k →
      ∑ i : Fin N, Y i = ∑ i : Fin N, (if i.val < k then pMinus else pPlus) →
      (∃ i : Fin N, ¬ i.val < k ∧ ∃ j : Fin N, ¬ j.val < k ∧ Y i ≠ Y j) →
      (univ : Finset (Fin N)).esymmSum d Y <
        (univ : Finset (Fin N)).esymmSum d (fun i ↦ if i.val < k then pMinus else pPlus)) := by
  let X'' : Fin N → ℝ := fun i ↦ if i.val < k then pMinus else pPlus
  let s₁ : Finset (Fin N) := univ.filter (fun i ↦ i.val < k)
  have hcard₁ : s₁.card = k := card_filter_lt_fin hk_lt_N.le
  have hcard₂ : s₁ᶜ.card = N - k := by rw [card_compl, Fintype.card_fin, hcard₁]
  have hX''s₁ : ∀ i ∈ s₁, X'' i = pMinus := fun i hi ↦ by simp [X'', (mem_filter.mp hi).2]
  have hX''s₂ : ∀ i ∈ s₁ᶜ, X'' i = pPlus := fun i hi ↦ by
    simp [X'', show ¬ i.val < k by simpa [s₁] using hi]
  have hYs₁ : ∀ i ∈ s₁, Y i = X'' i := fun i hi ↦ by rw [hYeq i (mem_filter.mp hi).2, hX''s₁ i hi]
  have hsum_s₂ : ∑ i ∈ s₁ᶜ, X'' i = (s₁ᶜ.card : ℝ) * pPlus := by
    rw [sum_congr rfl hX''s₂, sum_const, nsmul_eq_mul]
  have hterm_le : ∀ j, s₁.esymmSum j Y * s₁ᶜ.esymmSum (d - j) Y ≤
      s₁.esymmSum j X'' * s₁ᶜ.esymmSum (d - j) X'' := fun j ↦ by
    rw [esymmSum_congr s₁ j hYs₁, esymmSum_congr s₁ᶜ (d - j) (y := fun _ ↦ pPlus) hX''s₂,
      esymmSum_const]
    refine mul_le_mul_of_nonneg_left ?_
      (esymmSum_nonneg s₁ j fun i hi ↦ by rw [hX''s₁ i hi]; exact hpM.le)
    rcases Nat.eq_zero_or_pos (d - j) with hdj | hdj
    · simp [hdj]
    · by_cases hle2 : d - j ≤ s₁ᶜ.card
      · have havg : (∑ i ∈ s₁ᶜ, Y i) / (s₁ᶜ.card : ℝ) ≤ pPlus := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          rw [← union_compl s₁, sum_union disjoint_compl_right,
            sum_union disjoint_compl_right] at hsum_le; linarith [sum_congr rfl hYs₁]
        exact (esymmSum_le_choose_mul_avg_pow s₁ᶜ hdj hle2 (fun i _ ↦ hYnn i)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg
            (sum_nonneg fun i _ ↦ hYnn i) (Nat.cast_nonneg _)) havg _) (Nat.cast_nonneg _))
      · rw [esymmSum_of_gt s₁ᶜ (by omega), Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero, zero_mul]
  rw [← union_compl s₁, esymmSum_union_disjoint disjoint_compl_right,
    esymmSum_union_disjoint disjoint_compl_right]
  refine ⟨sum_le_sum fun j _ ↦ hterm_le j, fun hd₁ hd₂ hNk hsum_eq ⟨i, hi, j, hj, hne⟩ ↦ ?_⟩
  have havg_eq : (∑ r ∈ s₁ᶜ, Y r) / (s₁ᶜ.card : ℝ) = pPlus := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega))]
    rw [sum_union disjoint_compl_right, sum_union disjoint_compl_right] at hsum_eq
    linarith [sum_congr rfl hYs₁]
  refine sum_lt_sum (fun r _ ↦ hterm_le r) ⟨min k (d - 2), mem_range.mpr (by omega), ?_⟩
  rw [esymmSum_congr s₁ _ hYs₁, esymmSum_congr s₁ᶜ _ (y := fun _ ↦ pPlus) hX''s₂, esymmSum_const]
  refine mul_lt_mul_of_pos_left ?_ (esymmSum_pos s₁ (by rw [hcard₁]; exact min_le_left _ _)
    fun r hr ↦ by rw [hX''s₁ r hr]; exact hpM)
  rw [← havg_eq]
  exact esymmSum_lt_choose_mul_avg_pow_of_nonneg s₁ᶜ (by omega) (by rw [hcard₂]; omega)
    (fun r _ ↦ hYnn r) ⟨i, by simpa [s₁] using hi, j, by simpa [s₁] using hj, hne⟩

private lemma robinHood_band_step {N n₁ d : ℕ} {p pMinus pPlus q : ℝ}
    (hp0 : 0 < p) (hp_le : p ≤ pMinus) (hmp : pMinus ≤ pPlus) :
    ∀ (steps : ℕ) (Y : Fin N → ℝ),
      (∀ i : Fin N, i.val < n₁ → p ≤ Y i ∧ Y i ≤ pMinus) →
      (∀ i : Fin N, n₁ ≤ i.val → pPlus ≤ Y i ∧ Y i ≤ q) →
      (univ.filter (fun i : Fin N ↦ Y i < pMinus ∨ pPlus < Y i)).card ≤ steps →
      ∃ Z : Fin N → ℝ, (∀ i : Fin N, i.val < n₁ → p ≤ Z i ∧ Z i ≤ pMinus) ∧
        (∀ i : Fin N, n₁ ≤ i.val → pPlus ≤ Z i ∧ Z i ≤ q) ∧ (∑ i : Fin N, Z i = ∑ i, Y i) ∧
        (univ : Finset (Fin N)).esymmSum d Y ≤ (univ : Finset (Fin N)).esymmSum d Z ∧
        (2 ≤ d → d ≤ N → (∃ i : Fin N, Y i < pMinus) → (∃ j : Fin N, pPlus < Y j) →
          (univ : Finset (Fin N)).esymmSum d Y < (univ : Finset (Fin N)).esymmSum d Z) ∧
        ((∀ i : Fin N, Z i ≤ pPlus) ∨ (∀ i : Fin N, pMinus ≤ Z i)) := by
  intro steps; induction steps with
  | zero =>
    intro Y hL hR hcard
    have hnone : ∀ i : Fin N, ¬ (Y i < pMinus ∨ pPlus < Y i) := fun i h ↦ notMem_empty i
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard) ▸ mem_filter.mpr ⟨mem_univ i, h⟩)
    exact ⟨Y, hL, hR, rfl, le_rfl, fun _ _ ⟨i, hi⟩ _ ↦ absurd (Or.inl hi) (hnone i),
      Or.inl fun i ↦ le_of_not_gt fun h ↦ hnone i (Or.inr h)⟩
  | succ steps ih =>
    intro Y hL hR hcard
    by_cases hex : ∃ i : Fin N, Y i < pMinus ∧ ∃ j : Fin N, pPlus < Y j
    · rcases hex with ⟨i, hi, j, hj⟩
      have hiL : i.val < n₁ := by by_contra h; push Not at h; linarith [(hR i h).1]
      have hjR : n₁ ≤ j.val := by by_contra h; push Not at h; linarith [(hL j h).2]
      have hij : i ≠ j := fun h ↦ by subst h; omega
      set δ : ℝ := min (pMinus - Y i) (Y j - pPlus)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ₁ : δ ≤ pMinus - Y i := min_le_left _ _; have hδ₂ : δ ≤ Y j - pPlus := min_le_right _ _
      let Y' : Fin N → ℝ := Function.update (Function.update Y i (Y i + δ)) j (Y j - δ)
      have hY_other : ∀ r, r ≠ i → r ≠ j → Y' r = Y r := fun r hri hrj ↦ by simp [Y', hri, hrj]
      have hYpos : ∀ r : Fin N, 0 < Y r := fun r ↦ (lt_or_ge r.val n₁).elim
        (fun hr ↦ by linarith [(hL r hr).1]) (fun hr ↦ by linarith [(hR r hr).1])
      let bad (f : Fin N → ℝ) := univ.filter (fun r ↦ f r < pMinus ∨ pPlus < f r)
      have hssub : bad Y' ⊂ bad Y := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun r hr ↦ mem_filter.mpr ⟨mem_univ r, (eq_or_ne r i).elim (· ▸ Or.inl hi) fun hri ↦
            (eq_or_ne r j).elim (· ▸ Or.inr hj) fun hrj ↦
              hY_other r hri hrj ▸ (mem_filter.mp hr).2⟩,
          fun heq ↦ by
            rcases min_cases (pMinus - Y i) (Y j - pPlus) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · have hm : i ∈ bad Y' := heq ▸ mem_filter.mpr ⟨mem_univ i, Or.inl hi⟩
              simp only [bad, mem_filter, Y', Function.update_of_ne hij, Function.update_self, δ,
                hmin] at hm; rcases hm.2 with _ | _ <;> linarith
            · have hm : j ∈ bad Y' := heq ▸ mem_filter.mpr ⟨mem_univ j, Or.inr hj⟩
              simp only [bad, mem_filter, Y', Function.update_self, δ, hmin] at hm
              rcases hm.2 with _ | _ <;> linarith⟩
      obtain ⟨Z, hZL, hZR, hZsum, hZes, _, hZterm⟩ := ih Y'
        (fun r hr ↦ (eq_or_ne r i).elim (fun h ↦ by
            subst h; simp only [Y', Function.update_of_ne hij, Function.update_self]
            exact ⟨by linarith [(hL r hr).1], by linarith⟩)
          (fun hri ↦ by rw [hY_other r hri (fun h ↦ by subst h; omega)]; exact hL r hr))
        (fun r hr ↦ (eq_or_ne r j).elim (fun h ↦ by
            subst h; simp only [Y', Function.update_self]
            exact ⟨by linarith, by linarith [(hR r hr).2]⟩)
          (fun hrj ↦ by rw [hY_other r (fun h ↦ by subst h; omega) hrj]; exact hR r hr))
        (Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_lt_card hssub) hcard))
      refine ⟨Z, hZL, hZR, hZsum.trans ?_,
        (esymmSum_le_update_add_sub (mem_univ i) (mem_univ j) hij d
          (fun r _ ↦ (hYpos r).le) hδ_pos.le (by linarith)).trans hZes,
        fun hd₁ hd₂ _ _ ↦ (esymmSum_lt_update_add_sub (mem_univ i) (mem_univ j) hij hd₁
          (by simpa using hd₂) (fun r _ ↦ hYpos r) hδ_pos (by linarith)).trans_le hZes, hZterm⟩
      have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ _ hj', ← add_sum_erase _ _ hj', sum_congr rfl fun r hr ↦
          hY_other r (mem_erase.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1]
      simp only [Y', Function.update_of_ne hij, Function.update_self]; ring
    · push Not at hex
      exact ⟨Y, hL, hR, rfl, le_rfl, fun _ _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ absurd hj (not_lt.mpr (hex i hi j)),
        (em (∃ i : Fin N, Y i < pMinus)).elim (fun ⟨i, hi⟩ ↦ Or.inl (hex i hi))
          (fun h ↦ Or.inr (by push Not at h; exact h))⟩

private lemma esymmSum_twoBlock_via_robinHood {n₁ n₂ k d : ℕ} {p pMinus pPlus q : ℝ}
    (hp0 : 0 < p) (hp_le : p ≤ pMinus) (hmp : pMinus ≤ pPlus) (hq : pPlus < q)
    (hk_lt : k < n₁) (hk_lt_N : k < n₁ + n₂)
    (hsum_le : ∑ i : Fin (n₁ + n₂), (if i.val < n₁ then p else q) ≤
      ∑ i : Fin (n₁ + n₂), (if i.val < k then pMinus else pPlus)) :
    let X : Fin (n₁ + n₂) → ℝ := fun i ↦ if i.val < n₁ then p else q
    let X'' : Fin (n₁ + n₂) → ℝ := fun i ↦ if i.val < k then pMinus else pPlus
    (univ : Finset (Fin (n₁ + n₂))).esymmSum d X ≤ (univ : Finset (Fin (n₁ + n₂))).esymmSum d X'' ∧
    (2 ≤ d → d ≤ n₁ + n₂ → 1 ≤ n₂ → 2 ≤ n₁ + n₂ - k →
      ∑ i : Fin (n₁ + n₂), X i = ∑ i : Fin (n₁ + n₂), X'' i →
      (univ : Finset (Fin (n₁ + n₂))).esymmSum d X <
        (univ : Finset (Fin (n₁ + n₂))).esymmSum d X'') := by
  intro X X''
  have hterm : ∀ Y : Fin (n₁ + n₂) → ℝ, (∀ i, i.val < n₁ → p ≤ Y i ∧ Y i ≤ pMinus) →
      (∀ i, n₁ ≤ i.val → pPlus ≤ Y i ∧ Y i ≤ q) → ∑ i, Y i ≤ ∑ i, X'' i →
      ((∀ i, Y i ≤ pPlus) ∨ (∀ i, pMinus ≤ Y i)) →
      (univ : Finset (Fin (n₁ + n₂))).esymmSum d Y ≤
        (univ : Finset (Fin (n₁ + n₂))).esymmSum d X'' := fun Y hYL hYR hYs hYt ↦ by
    have hYnn : ∀ i : Fin (n₁ + n₂), 0 ≤ Y i := fun i ↦ (lt_or_ge i.val n₁).elim
      (fun hi ↦ by linarith [(hYL i hi).1]) (fun hi ↦ by linarith [(hYR i hi).1])
    exact hYt.elim (fun hc1 ↦ esymmSum_mono _ d (fun i _ ↦ hYnn i) fun i _ ↦ by
        dsimp only [X'']; split_ifs with hik
        · exact (hYL i (lt_trans hik hk_lt)).2
        · exact hc1 i)
      (fun hc2 ↦ (esymmSum_twoBlock_of_eq_left (by linarith) hk_lt_N hYnn
        (fun i hik ↦ le_antisymm (hYL i (lt_trans hik hk_lt)).2 (hc2 i)) hYs).1)
  obtain ⟨Y, hYL, hYR, hYsum, hYes, hYstrict, hYterm⟩ :=
    robinHood_band_step (N := n₁ + n₂) (n₁ := n₁) (d := d) (q := q) hp0 hp_le hmp (n₁ + n₂) X
      (fun i hi ↦ ⟨by simp [X, hi], by simp only [X, hi, ↓reduceIte]; exact hp_le⟩)
      (fun i hi ↦ ⟨by simp only [X, show ¬ i.val < n₁ by omega, ↓reduceIte]; exact hq.le,
        by simp [X, show ¬ i.val < n₁ by omega]⟩) ((card_filter_le _ _).trans (by simp))
  refine ⟨hYes.trans (hterm Y hYL hYR (by rw [hYsum]; exact hsum_le) hYterm),
    fun hd₁ hd₂ hn₂ hNk hsum_eq ↦ ?_⟩
  by_cases hlt_p : p < pMinus
  · exact (hYstrict hd₁ hd₂
      ⟨⟨0, by omega⟩, by simp only [X, show (0 : ℕ) < n₁ by omega, ↓reduceIte]; exact hlt_p⟩
      ⟨⟨n₁, by omega⟩, by simp only [X, lt_self_iff_false, ↓reduceIte]; exact hq⟩).trans_le
      (hterm Y hYL hYR (by rw [hYsum, hsum_eq]) hYterm)
  · exact (esymmSum_twoBlock_of_eq_left (by linarith) hk_lt_N
      (fun i ↦ by dsimp only [X]; split_ifs <;> linarith)
      (fun i hik ↦ by simp [X, lt_trans hik hk_lt, le_antisymm hp_le (le_of_not_gt hlt_p)])
      hsum_eq.le).2 hd₁ hd₂ hNk hsum_eq ⟨⟨k, by omega⟩, by simp, ⟨n₁, by omega⟩, by simp; omega,
        by simp only [X, hk_lt, ↓reduceIte, lt_self_iff_false]; linarith⟩

private lemma twoPartShift_esymm_le_and_lt {P Q r d : ℕ} {p q : ℝ}
    (hQ : 1 ≤ Q) (hPQ : Q + 2 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hle : ((P - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * q) (hrQ : r ≤ Q) :
    let p' := (P : ℝ) * p / ((P - 1 : ℕ) : ℝ); let q' := (Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ)
    (∑ k ∈ range (d + 1),
        ((P - r).choose k : ℝ) * p ^ k * ((Q - r).choose (d - k) : ℝ) * q ^ (d - k) ≤
      ∑ k ∈ range (d + 1),
        ((P - 1 - r).choose k : ℝ) * p' ^ k * ((Q + 1 - r).choose (d - k) : ℝ) * q' ^ (d - k)) ∧
    (r = 0 → 2 ≤ d → d ≤ P + Q →
      ∑ k ∈ range (d + 1),
        ((P - r).choose k : ℝ) * p ^ k * ((Q - r).choose (d - k) : ℝ) * q ^ (d - k) <
      ∑ k ∈ range (d + 1),
        ((P - 1 - r).choose k : ℝ) * p' ^ k * ((Q + 1 - r).choose (d - k) : ℝ) * q' ^ (d - k)) := by
  intro p' q'
  obtain ⟨_, hp_le_min, hmin_le_max, hmax_lt_q⟩ := twoPartShift_bounds hQ hPQ hp0 hq0 hle
  set n₁ := P - r; set n₂ := Q - r; set n₁' := P - 1 - r; set n₂' := Q + 1 - r
  have hsum_eq_of : ∀ (f : Fin (n₁ + n₂) → ℝ) (a b : ℕ) (x y : ℝ),
      (univ : Finset (Fin (n₁ + n₂))).esymmSum 1 f =
        ∑ j ∈ range 2, (a.choose j : ℝ) * x ^ j * (b.choose (1 - j) : ℝ) * y ^ (1 - j) →
      ∑ i : Fin (n₁ + n₂), f i = (a : ℝ) * x + (b : ℝ) * y := fun f a b x y h ↦ by
    rw [esymmSum_one, sum_range_succ, sum_range_one] at h; simp at h; linarith
  have hsum1 := hsum_eq_of _ n₁ n₂ p q (by
    simpa [Nat.add_sub_cancel_left] using
      esymmSum_twoBlock_fin (N := n₁ + n₂) (k := n₁) (by omega) 1 p q)
  have hsum2 := hsum_eq_of _ n₁' n₂' p' q'
    (esymmSum_twoBlock_sorted (N := n₁ + n₂) (n₁' := n₁') (n₂' := n₂') (by omega) 1 p' q')
  have htot : ((P - 1 : ℕ) : ℝ) * p' + ((Q + 1 : ℕ) : ℝ) * q' = (P : ℝ) * p + (Q : ℝ) * q := by
    dsimp only [p', q']; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  rw [show ∑ j ∈ range (d + 1), (n₁.choose j : ℝ) * p ^ j * (n₂.choose (d - j) : ℝ) * q ^ (d - j) =
        (univ : Finset (Fin (n₁ + n₂))).esymmSum d (fun i ↦ if i.val < n₁ then p else q) from by
      simpa [Nat.add_sub_cancel_left] using (esymmSum_twoBlock_fin (N := n₁ + n₂) (k := n₁)
        (by omega) d p q).symm,
    ← esymmSum_twoBlock_sorted (N := n₁ + n₂) (n₁' := n₁') (n₂' := n₂') (by omega) d p' q']
  have hres := esymmSum_twoBlock_via_robinHood (n₁ := n₁) (n₂ := n₂)
    (k := if p' ≤ q' then n₁' else n₂') (d := d) hp0 hp_le_min hmin_le_max hmax_lt_q
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by
      rw [hsum1, hsum2]; rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp only [n₁, n₂, n₁', n₂', Nat.sub_zero, htot, le_rfl]
      · exact (twoPartShift_rem_sum_lt hQ hPQ hp0 hq0 hle hr0 hrQ).le)
  refine ⟨hres.1, fun hr0 hd₁ hd₂ ↦ hres.2 hd₁ (by omega) (by omega) (by split_ifs <;> omega) ?_⟩
  rw [hsum1, hsum2]; subst hr0; simp only [n₁, n₂, n₁', n₂', Nat.sub_zero, htot]

/-- Strict inequality at $r = 0$ for all $2 \le m \le P + Q$. -/
theorem twoPartBasis_zero_lt_shift {P Q m : ℕ} {p q : ℝ}
    (hQ : 1 ≤ Q) (hPQ : Q + 2 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hle : ((P - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * q) (hm₁ : 2 ≤ m) (hm₂ : m ≤ P + Q) :
    let p' := (P : ℝ) * p / ((P - 1 : ℕ) : ℝ); let q' := (Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ)
    twoPartBasis m 0 P Q p q < twoPartBasis m 0 (P - 1) (Q + 1) p' q' := by
  intro p' q'
  rw [twoPartBasis_eq_mul_sum (by omega : 2 * 0 ≤ m),
    twoPartBasis_eq_mul_sum (by omega : 2 * 0 ≤ m)]
  simpa only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.mul_zero,
    Nat.sub_zero] using (twoPartShift_esymm_le_and_lt (r := 0) (d := m) hQ hPQ hp0 hq0 hle
    (Nat.zero_le Q)).2 rfl hm₁ hm₂

/-- Monotonicity of the two-part basis under part shifting: $N_{m, r}(R) \le N_{m, r}(R')$ for
all $0 \le r \le \lfloor m / 2 \rfloor$. -/
theorem twoPartBasis_le_shift {P Q m r : ℕ} {p q : ℝ}
    (hQ : 1 ≤ Q) (hPQ : Q + 2 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hle : ((P - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * q) (hr : 2 * r ≤ m) :
    let p' := (P : ℝ) * p / ((P - 1 : ℕ) : ℝ); let q' := (Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ)
    twoPartBasis m r P Q p q ≤ twoPartBasis m r (P - 1) (Q + 1) p' q' := by
  intro p' q'
  have hp'0 := twoPartShift_p'_pos hPQ hp0; have hq'0 := twoPartShift_q'_pos hQ hq0
  by_cases hrQ : r ≤ Q
  · rw [twoPartBasis_eq_mul_sum hr, twoPartBasis_eq_mul_sum hr]
    have hrew : ∀ (A : ℕ) (a : ℝ), 1 ≤ A → r ≤ A → (A.descFactorial r : ℝ) * a ^ r =
        ((A : ℝ) * a) ^ r * ∏ i ∈ range r, (1 - (i : ℝ) / A) := fun A a hA hrA ↦ by
      rw [descFactorial_cast_eq_prod, mul_pow, mul_assoc, mul_comm (a ^ r), ← mul_assoc,
        show (A : ℝ) ^ r = ∏ _i ∈ range r, (A : ℝ) by simp, ← prod_mul_distrib]
      refine congrArg (· * a ^ r) (prod_congr rfl fun i hi ↦ ?_)
      rw [Nat.cast_sub (le_trans (le_of_lt (mem_range.mp hi)) hrA)]
      field_simp [Nat.cast_ne_zero.mpr (by omega : A ≠ 0)]
    refine mul_le_mul ?_ (twoPartShift_esymm_le_and_lt (d := m - 2 * r) hQ hPQ hp0 hq0 hle hrQ).1
      (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [hrew P p (by omega) (by omega), hrew Q q hQ hrQ,
      hrew (P - 1) p' (by omega) (by omega), hrew (Q + 1) q' (by omega) (by omega),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have hdiv : ∀ (i A : ℕ), 1 ≤ A → i ≤ A → (0 : ℝ) ≤ 1 - (i : ℝ) / A := fun i A hA hiA ↦
      sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hiA))
    have hprod : ∏ i ∈ range r, ((1 - (i : ℝ) / P) * (1 - (i : ℝ) / Q)) ≤
        ∏ i ∈ range r, ((1 - (i : ℝ) / ((P - 1 : ℕ) : ℝ)) * (1 - (i : ℝ) / ((Q + 1 : ℕ) : ℝ))) :=
      prod_le_prod₀ (fun i hi ↦ mul_nonneg (hdiv i P (by omega) (by have := mem_range.mp hi; omega))
          (hdiv i Q hQ (by have := mem_range.mp hi; omega)))
        fun i hi ↦ (Nat.eq_zero_or_pos i).elim (fun h ↦ by simp [h])
          (fun hi0 ↦ (twoPartShift_factor_lt hQ hPQ hi0 (by have := mem_range.mp hi; omega)).le)
    rw [prod_mul_distrib, prod_mul_distrib] at hprod
    linarith [mul_le_mul_of_nonneg_left hprod
      (by positivity : 0 ≤ ((P : ℝ) * p) ^ r * ((Q : ℝ) * q) ^ r)]
  · rw [twoPartBasis_eq_mul_sum hr, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : Q < r)]
    simpa only [Nat.cast_zero, zero_mul, mul_zero] using
      twoPartBasis_nonneg m r (P - 1) (Q + 1) hp'0.le hq'0.le

/-- Counterexample showing that strict inequality $N_{m,r}(R) < N_{m,r}(R')$ fails for positive
$r \le m/2$: at $P = 3$, $Q = 1$, $m = 2$, $r = 1$, $p = 1/6$, $q = 1/2$, every hypothesis holds
yet both sides equal $1/4$. -/
theorem not_twoPartBasis_strict_lt_shift_of_pos :
    ¬ ∀ (P Q m r : ℕ) (p q : ℝ),
      1 ≤ Q → Q + 2 ≤ P → 0 < p → 0 < q → (P : ℝ) * p + (Q : ℝ) * q = 1 →
      ((P - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * q → 2 ≤ m → m ≤ P + Q → 2 * r ≤ m →
      twoPartBasis m r P Q p q <
        twoPartBasis m r (P - 1) (Q + 1)
          ((P : ℝ) * p / ((P - 1 : ℕ) : ℝ)) ((Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ)) := by
  intro h
  have hlt := h 3 1 2 1 (1 / 6) (1 / 2) (by omega) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  have hval : ∀ (P Q : ℕ) (p q : ℝ),
      twoPartBasis 2 1 P Q p q = (P : ℝ) * p * ((Q : ℝ) * q) := fun P Q p q ↦ by
    rw [twoPartBasis_eq_mul_sum (by omega : 2 * 1 ≤ 2)]; simp
  have hlhs : twoPartBasis 2 1 3 1 (1 / 6) (1 / 2) = 1 / 4 := by rw [hval]; norm_num
  have hrhs : twoPartBasis 2 1 (3 - 1) (1 + 1)
      ((3 : ℝ) * (1 / 6) / ((3 - 1 : ℕ) : ℝ)) ((1 : ℝ) * (1 / 2) / ((1 + 1 : ℕ) : ℝ)) =
      1 / 4 := by
    rw [hval]; norm_num
  linarith

/-- **Part-shifting improvement**: if $P \ge Q + 2$, $p, q > 0$, $Pp + Qq = 1$, and
$(P - 1) p \le Q q$, then shifting one vertex from the larger part to the smaller part while
preserving part-weight totals strictly increases $d_{K_m}$ for every $2 \le m \le P + Q$. -/
theorem cliqueDensity_twoPart_lt_shift {P Q : ℕ} {p q : ℝ}
    (hQ : 1 ≤ Q) (hPQ : Q + 2 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) (hle : ((P - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * q)
    {m : ℕ} (hm₁ : 2 ≤ m) (hm₂ : m ≤ P + Q) :
    (twoPartWeightedGraph P Q p q hp0.le hq0.le hsum).cliqueDensity m <
      (twoPartWeightedGraph (P - 1) (Q + 1)
        ((P : ℝ) * p / ((P - 1 : ℕ) : ℝ)) ((Q : ℝ) * q / ((Q + 1 : ℕ) : ℝ))
        (twoPartShift_p'_pos hPQ hp0).le (twoPartShift_q'_pos hQ hq0).le
        (twoPartShift_sum_eq hPQ hsum)).cliqueDensity m := by
  obtain ⟨c, hc_pos, hexpand⟩ := exists_pos_coeffs_cliqueDensity_twoPart (m := m) (by omega)
  rw [hexpand, hexpand]
  refine sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left
      (twoPartBasis_le_shift hQ hPQ hp0 hq0 hle (by omega : 2 * r.val ≤ m)) (hc_pos r).le)
    ⟨⟨0, Nat.zero_lt_succ _⟩, mem_univ _, mul_lt_mul_of_pos_left
      (twoPartBasis_zero_lt_shift hQ hPQ hp0 hq0 hle hm₁ hm₂) (hc_pos _)⟩

/-- Packaged form of the part-shifting improvement on $\mathrm{Fin}\,P \oplus \mathrm{Fin}\,Q$:
returns a weighted graph $R'$ with bipartite $> 1/2$ threshold graph strictly beating
$R(p, P; q, Q)$ for all $2 \le m \le P + Q$. -/
theorem exists_twoPart_shift_strict_gt {P Q : ℕ} {p q : ℝ}
    (hQ : 1 ≤ Q) (hPQ : Q + 2 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) (hle : ((P - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * q) :
    ∃ R' : WeightedGraph (Fin P ⊕ Fin Q), (R'.thresholdGraph (1 / 2)).Colorable 2 ∧
      ∀ m, 2 ≤ m → m ≤ P + Q →
        (twoPartWeightedGraph P Q p q hp0.le hq0.le hsum).cliqueDensity m < R'.cliqueDensity m := by
  let R₀ := twoPartWeightedGraph (P - 1) (Q + 1) _ _
    (twoPartShift_p'_pos hPQ hp0).le (twoPartShift_q'_pos hQ hq0).le (twoPartShift_sum_eq hPQ hsum)
  let e : (Fin (P - 1) ⊕ Fin (Q + 1)) ≃ (Fin P ⊕ Fin Q) :=
    (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm
  obtain ⟨C⟩ := twoPartWeightedGraph_thresholdGraph_colorable (P - 1) (Q + 1) _ _
    (twoPartShift_p'_pos hPQ hp0).le (twoPartShift_q'_pos hQ hq0).le (twoPartShift_sum_eq hPQ hsum)
  refine ⟨R₀.reindex e, ⟨SimpleGraph.Coloring.mk (fun v ↦ C (e.symm v)) fun hadj ↦
      C.valid ((WeightedGraph.thresholdGraph_reindex_adj e R₀ (1 / 2)).mp hadj)⟩,
    fun m hm₁ hm₂ ↦ by rw [WeightedGraph.cliqueDensity_reindex]; exact
      cliqueDensity_twoPart_lt_shift hQ hPQ hp0 hq0 hsum hle hm₁ hm₂⟩

/-! ### 6. Equal-Part Weight-Averaging Improvement (Lemma `\ref{P3-3}`) -/

private lemma pair_sign_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (x y : ℕ) :
    0 ≤ ((q - p) / 2) * (p ^ x * q ^ y - p ^ y * q ^ x) *
      ((1 / 2 : ℝ) ^ x - (1 / 2 : ℝ) ^ y) := by
  have hle_case : ∀ a b : ℕ, a ≤ b → 0 ≤ ((q - p) / 2) * (p ^ a * q ^ b - p ^ b * q ^ a) *
      ((1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b) := fun a b hab ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
    have hmono : 0 ≤ (q - p) * (q ^ k - p ^ k) := (le_total p q).elim
      (fun h ↦ mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hp h k)))
      (fun h ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (pow_le_pow_left₀ hq h k)))
    rw [pow_add, pow_add, show ((q - p) / 2) * (p ^ a * (q ^ a * q ^ k) - p ^ a * p ^ k * q ^ a) =
      (p ^ a * q ^ a / 2) * ((q - p) * (q ^ k - p ^ k)) by ring]
    exact mul_nonneg (mul_nonneg (by positivity) hmono)
      (sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab))
  exact (le_total x y).elim (hle_case x y) (fun h ↦ by linarith [hle_case y x h])

/-- **Equal-part weight-averaging improvement**: if $P \ge 1$ and $p, q > 0$ satisfy $p \neq q$
and $Pp + Pq = 1$, then replacing the weights of one vertex from each part by $(p + q) / 2$
preserves the bipartite $> 1/2$ threshold graph and strictly increases $d_{K_m}$ for every
$2 \le m \le 2P$. -/
theorem exists_twoPart_equal_strict_gt {P : ℕ} {p q : ℝ}
    (hP : 1 ≤ P) (hp0 : 0 < p) (hq0 : 0 < q)
    (hsum : (P : ℝ) * p + (P : ℝ) * q = 1) (hne : p ≠ q) :
    ∃ R' : WeightedGraph (Fin P ⊕ Fin P), (R'.thresholdGraph (1 / 2)).Colorable 2 ∧
      ∀ m, 2 ≤ m → m ≤ 2 * P →
        (twoPartWeightedGraph P P p q hp0.le hq0.le hsum).cliqueDensity m < R'.cliqueDensity m := by
  let R := twoPartWeightedGraph P P p q hp0.le hq0.le hsum
  let u₀ : Fin P := ⟨0, hP⟩; let u : Fin P ⊕ Fin P := Sum.inl u₀
  let v : Fin P ⊕ Fin P := Sum.inr u₀; have huv : u ≠ v := by simp [u, v]
  refine ⟨avgPairGraph R huv,
    twoPartWeightedGraph_thresholdGraph_colorable P P p q hp0.le hq0.le hsum,
    fun m hm₁ hm₂ ↦ cliqueDensity_lt_avgPairGraph R huv (by rintro (_ | _) <;> assumption)
      (fun _ _ h ↦ twoPartWeightedGraph_eWeight_pos hp0.le hq0.le hsum h) hne hm₁
      (by simpa [Fintype.card_sum, Fintype.card_fin, two_mul] using hm₂) ?_⟩
  set W : Finset (Fin P ⊕ Fin P) := (univ.erase u).erase v
  refine sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ (by norm_num : (0 : ℝ) < 2))
  rw [← sum_sub_distrib, sum_congr rfl (g := fun T ↦ ((q - p) / 2) *
      ((1 / 2 : ℝ) ^ (T.filter (·.isLeft)).card - (1 / 2 : ℝ) ^ (T.filter (·.isRight)).card) *
      (p ^ (T.filter (·.isLeft)).card * q ^ (T.filter (·.isRight)).card *
        (1 / 2 : ℝ) ^ ((T.filter (·.isLeft)).card.choose 2 +
          (T.filter (·.isRight)).card.choose 2))) fun T hT ↦ by
    have hsubT := (mem_powersetCard.mp hT).1
    rw [cliqueTerm_twoPart hp0.le hq0.le hsum T,
      prod_eWeight_twoPart_inl hp0.le hq0.le hsum
        (fun h ↦ notMem_erase u _ (erase_subset v _ (hsubT h))),
      prod_eWeight_twoPart_inr hp0.le hq0.le hsum (fun h ↦ notMem_erase v _ (hsubT h)),
      show R.vWeight u = p from rfl, show R.vWeight v = q from rfl]; ring,
    show W = (univ.erase u₀).disjSum (univ.erase u₀) by
      ext z; rcases z with _ | _ <;> simp [W, u, v, u₀],
    sum_powersetCard_disjSum _ _ (m - 1) (fun x y ↦ ((q - p) / 2) *
      ((1 / 2 : ℝ) ^ x - (1 / 2 : ℝ) ^ y) *
      (p ^ x * q ^ y * (1 / 2 : ℝ) ^ (x.choose 2 + y.choose 2))),
    show m - 1 + 1 = m by omega, card_erase_of_mem (mem_univ u₀),
    card_univ, Fintype.card_fin, two_mul_sum_range_reflect]
  refine sum_nonneg fun x hx ↦ ?_; have := mem_range.mp hx
  rw [show m - 1 - (m - 1 - x) = x by omega, add_comm ((m - 1 - x).choose 2)]
  convert mul_nonneg (show 0 ≤ ((P - 1).choose x : ℝ) * ((P - 1).choose (m - 1 - x) : ℝ) *
      (1 / 2 : ℝ) ^ (x.choose 2 + (m - 1 - x).choose 2) by positivity)
    (pair_sign_nonneg hp0.le hq0.le x (m - 1 - x)) using 1; ring

end RamseyTuran

end Papers.arxiv_2403_12919
