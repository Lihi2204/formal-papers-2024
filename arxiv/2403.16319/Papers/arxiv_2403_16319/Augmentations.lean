module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16319.Basic
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán Densities of Hypergraph and Graph Augmentations

This module formalizes the Turán density results for `r`-augmentations of `(k + 1)`-partite
`k`-uniform hypergraphs and `3`-colorable graphs from Noga Alon, *Erasure list-decodable codes
and Turán hypercube problems* (`arXiv:2403.16319`, §§1.4 and 2.1):

1. **Convexity and binomial averaging**: piecewise falling-factorial polynomial `polyChoose`,
   its convexity via monotone nonnegative products, Jensen lower bounds for binomial sums,
   and exact binomial identities.
2. **Stem-link reduction and Erdős (1964) transfer**: for a `k`-uniform `(k + 1)`-partite
   hypergraph `H` (`1 ≤ k`) and any dense `r`-uniform hypergraph `G`, averaging over `(r + 1)`-
   element vertex sets and `(r - k)`-element stems yields a `(k + 1)`-uniform stem-link
   hypergraph dense enough to contain a complete `(k + 1)`-partite `(k + 1)`-uniform
   hypergraph, which lifts to an embedding of `augmentation H r` in `G`.
3. **Vanishing Turán densities**: `tendsto_singleTuranDensity_augmentation` (for `(k + 1)`-partite
   `k`-uniform hypergraphs, together with the disjoint-subset partition form
   `tendsto_singleTuranDensity_augmentation_of_partition`) and
   `tendsto_singleTuranDensity_graphAugmentation` (for `3`-colorable graphs).
4. **Hypercube embedding remark**: `exists_augmentation_embeds_finset_of_card_ge`,
   `exists_augmentation_embeds_of_card_ge`, `exists_graphAugmentation_embeds_finset_of_card_ge`,
   and `exists_graphAugmentation_embeds_of_card_ge`, showing via binomial second-moment
   concentration that every constant-density family in the `n`-cube embeds an `r`-augmentation
   for some `r` when `n` is sufficiently large.

## Main declarations

- `Papers.«arxiv-2403.16319».exists_partColoring_iff_partition`
- `Papers.«arxiv-2403.16319».exists_augmentation_embeds_of_card_edges_ge`
- `Papers.«arxiv-2403.16319».tendsto_singleTuranDensity_augmentation`
- `Papers.«arxiv-2403.16319».tendsto_singleTuranDensity_augmentation_of_partition`
- `Papers.«arxiv-2403.16319».tendsto_singleTuranDensity_graphAugmentation`
- `Papers.«arxiv-2403.16319».exists_augmentation_embeds_finset_of_card_ge`
- `Papers.«arxiv-2403.16319».exists_augmentation_embeds_of_card_ge`
- `Papers.«arxiv-2403.16319».exists_graphAugmentation_embeds_finset_of_card_ge`
- `Papers.«arxiv-2403.16319».exists_graphAugmentation_embeds_of_card_ge`

## Source correspondence

- `main.tex`:
  - Section 1.4 (`Graph and hypergraph augmentations`) and Section 2.1 (`Augmentations`):
    - Proposition 1.5: `tendsto_singleTuranDensity_augmentation`,
      `tendsto_singleTuranDensity_augmentation_of_partition`.
    - Proposition 1.4: `tendsto_singleTuranDensity_graphAugmentation`.
    - Remark following Propositions 1.4 and 1.5:
      `exists_augmentation_embeds_finset_of_card_ge`,
      `exists_augmentation_embeds_of_card_ge`,
      `exists_graphAugmentation_embeds_finset_of_card_ge`,
      `exists_graphAugmentation_embeds_of_card_ge`.
-/

public section

namespace Papers.arxiv_2403_16319

open Finset Filter

/-! ### 1. Partition equivalence and degenerate `edges = ∅` / `k = 0` reductions -/

section PartiteAndBase

/-- A `k`-uniform hypergraph `H` admits a `(k + 1)`-coloring whose edges are rainbow (every
edge contains at most one vertex of each color) if and only if its vertex set decomposes as a
pairwise disjoint union of `k + 1` subsets each meeting every edge in at most one vertex. -/
theorem exists_partColoring_iff_partition {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) :
    (∃ part : V → Fin (k + 1),
      ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → part u ≠ part v) ↔
    (∃ parts : Fin (k + 1) → Finset V,
      Pairwise (fun i j ↦ Disjoint (parts i) (parts j)) ∧
      Finset.univ.biUnion parts = Finset.univ ∧
      ∀ e ∈ H.edges, ∀ i : Fin (k + 1), (e ∩ parts i).card ≤ 1) := by
  classical
  constructor
  · rintro ⟨part, hpart⟩
    refine ⟨fun i ↦ Finset.univ.filter (fun v ↦ part v = i), ?_, ?_, ?_⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rw [Finset.mem_filter] at hvi hvj
      exact hij (hvi.2.symm.trans hvj.2)
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨part v, rfl⟩
    · intro e he i
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra hne
      have hu_part : part u = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      have hv_part : part v = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      exact hpart e he u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne
        (hu_part.trans hv_part.symm)
  · rintro ⟨parts, hdisj, hcover, hinter⟩
    have hex : ∀ v : V, ∃ i : Fin (k + 1), v ∈ parts i := fun v ↦ by
      have hv : v ∈ Finset.univ.biUnion parts := hcover.symm ▸ Finset.mem_univ v
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact ⟨i, hvi⟩
    let part : V → Fin (k + 1) := fun v ↦ Classical.choose (hex v)
    have hmem_part : ∀ v : V, v ∈ parts (part v) := fun v ↦ Classical.choose_spec (hex v)
    refine ⟨part, fun e he u hu v hv huv hcol ↦ ?_⟩
    have hu_inter : u ∈ e ∩ parts (part u) := Finset.mem_inter.mpr ⟨hu, hmem_part u⟩
    have hv_inter : v ∈ e ∩ parts (part u) :=
      Finset.mem_inter.mpr ⟨hv, hcol ▸ hmem_part v⟩
    have hcard := hinter e he (part u)
    rw [Finset.card_le_one] at hcard
    exact huv (hcard u hu_inter v hv_inter)

private lemma singleTuranDensity_augmentation_of_edges_empty {k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {H : TauCeti.UniformHypergraph k V} (hH : H.edges = ∅)
    (r : ℕ) :
    TauCeti.UniformHypergraph.singleTuranDensity (augmentation H r) = 0 := by
  classical
  have haug_empty : (augmentation H r).edges = ∅ := by
    by_cases hkr : k ≤ r
    · rw [augmentation_of_le H hkr, hH, Finset.image_empty]
    · ext e
      rw [mem_edges_augmentation_iff]
      exact ⟨fun ⟨h, _⟩ ↦ absurd h hkr, fun he ↦ absurd he (Finset.notMem_empty e)⟩
  let n : ℕ := max r (Fintype.card V + (r - k))
  have hrn : r ≤ n := le_max_left _ _
  have hcard_le : Fintype.card (V ⊕ Fin (r - k)) ≤ n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_max_right r (Fintype.card V + (r - k))
  let φ : V ⊕ Fin (r - k) ≃ Fin (Fintype.card (V ⊕ Fin (r - k))) := Fintype.equivFin _
  let f : V ⊕ Fin (r - k) → Fin n := fun x ↦ Fin.castLE hcard_le (φ x)
  have hfinj : Function.Injective f := (Fin.castLE_injective hcard_le).comp φ.injective
  have hturan0 : TauCeti.UniformHypergraph.singleTuranNumber (augmentation H r) n = 0 := by
    rw [TauCeti.UniformHypergraph.singleTuranNumber_def,
      TauCeti.UniformHypergraph.turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦ ?_)
    rw [TauCeti.UniformHypergraph.mem_freeHypergraphs_iff,
      TauCeti.UniformHypergraph.isFree_singletonFamily_iff] at hG
    exfalso
    refine hG (TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f,
      TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj,
        TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    rw [haug_empty] at he
    exact absurd he (Finset.notMem_empty e)
  refine le_antisymm ?_ (TauCeti.UniformHypergraph.singleTuranDensity_nonneg _)
  have hle := TauCeti.UniformHypergraph.singleTuranDensity_le_singleTuranNumber_div_choose
    (augmentation H r) hrn
  rw [hturan0, Nat.cast_zero, zero_div] at hle
  exact hle

private lemma singleTuranDensity_augmentation_zero {V : Type*}
    [Fintype V] [DecidableEq V] {H : TauCeti.UniformHypergraph 0 V} (r : ℕ) :
    TauCeti.UniformHypergraph.singleTuranDensity (augmentation H r) = 0 := by
  classical
  let n : ℕ := Fintype.card V + r
  have hrn : r ≤ n := Nat.le_add_left r (Fintype.card V)
  have hturan0 : TauCeti.UniformHypergraph.singleTuranNumber (augmentation H r) n = 0 := by
    rw [TauCeti.UniformHypergraph.singleTuranNumber_def,
      TauCeti.UniformHypergraph.turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦ ?_)
    rw [TauCeti.UniformHypergraph.mem_freeHypergraphs_iff,
      TauCeti.UniformHypergraph.isFree_singletonFamily_iff] at hG
    suffices hGe : G.edges = ∅ by simp [hGe]
    by_contra hGne
    obtain ⟨eG, heG⟩ := Finset.nonempty_iff_ne_empty.mpr hGne
    have heG_card : eG.card = r := G.edge_card eG heG
    have hcomp_card : (Finset.univ \ eG).card = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ eG), Finset.card_univ,
        Fintype.card_fin, heG_card]
      omega
    let eFin : Fin r ≃ ↥eG := (eG.equivFinOfCardEq heG_card).symm
    let eV : V ≃ ↥(Finset.univ \ eG) :=
      (Fintype.equivFin V).trans ((Finset.univ \ eG).equivFinOfCardEq hcomp_card).symm
    let f : V ⊕ Fin (r - 0) → Fin n := fun x ↦
      match x with
      | Sum.inl v => (eV v).1
      | Sum.inr j => (eFin j).1
    have hfinj : Function.Injective f := by
      rintro (v₁ | j₁) (v₂ | j₂) h
      · exact congrArg Sum.inl (eV.injective (Subtype.ext h))
      · exfalso
        have hv : (eV v₁).1 ∈ Finset.univ \ eG := (eV v₁).2
        have hj : (eFin j₂).1 ∈ eG := (eFin j₂).2
        rw [Finset.mem_sdiff] at hv
        have h' : (eV v₁).1 = (eFin j₂).1 := h
        exact hv.2 (h' ▸ hj)
      · exfalso
        have hj : (eFin j₁).1 ∈ eG := (eFin j₁).2
        have hv : (eV v₂).1 ∈ Finset.univ \ eG := (eV v₂).2
        rw [Finset.mem_sdiff] at hv
        have h' : (eFin j₁).1 = (eV v₂).1 := h
        exact hv.2 (h'.symm ▸ hj)
      · exact congrArg Sum.inr (eFin.injective (Subtype.ext h))
    refine hG (TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f,
      TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj,
        TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    rw [mem_edges_augmentation_iff] at he
    obtain ⟨_, e₀, he₀, rfl⟩ := he
    have he₀_empty : e₀ = ∅ := Finset.card_eq_zero.mp (H.edge_card e₀ he₀)
    have himg : (e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (r - 0))).map ⟨Sum.inr, Sum.inr_injective⟩).image f = eG := by
      ext y
      simp only [he₀_empty, Finset.map_empty, Finset.empty_union, Finset.mem_image,
        Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        exists_exists_eq_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact (eFin j).2
      · intro hy
        exact ⟨eFin.symm ⟨y, hy⟩, by simp [f]⟩
    rwa [himg]
  refine le_antisymm ?_ (TauCeti.UniformHypergraph.singleTuranDensity_nonneg _)
  have hle := TauCeti.UniformHypergraph.singleTuranDensity_le_singleTuranNumber_div_choose
    (augmentation H r) hrn
  rw [hturan0, Nat.cast_zero, zero_div] at hle
  exact hle

end PartiteAndBase

/-! ### 2. Convexity of `polyChoose` and binomial identities -/

section BinomialConvexity

private noncomputable def polyChoose (d : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range d, max (x - (j : ℝ)) 0

private lemma polyChoose_nonneg (d : ℕ) (x : ℝ) : 0 ≤ polyChoose d x :=
  Finset.prod_nonneg fun _ _ ↦ le_max_right _ _

private lemma polyChoose_mono (d : ℕ) : Monotone (polyChoose d) := by
  intro x y hxy
  refine Finset.prod_le_prod₀ (fun _ _ ↦ le_max_right _ _) (fun j _ ↦ ?_)
  exact max_le_max (sub_le_sub_right hxy _) le_rfl

private lemma convexOn_max_sub (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (x - c) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  have hlin : (a * x + b * y) - c = a * (x - c) + b * (y - c) := by
    calc (a * x + b * y) - c = (a * x + b * y) - (a + b) * c := by rw [hab, one_mul]
      _ = a * (x - c) + b * (y - c) := by ring
  rw [hlin]
  refine max_le ?_ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

private lemma convexOn_mul_of_monotone {g h : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h)
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hgm : Monotone g) (hhm : Monotone h) :
    ConvexOn ℝ Set.univ (fun x ↦ g x * h x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hgx := hg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hhx := hh.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hgx hhx
  have hmul : g (a * x + b * y) * h (a * x + b * y) ≤
      (a * g x + b * g y) * (a * h x + b * h y) :=
    mul_le_mul hgx hhx (hh0 _) (add_nonneg (mul_nonneg ha (hg0 x)) (mul_nonneg hb (hg0 y)))
  have hmono_prod : 0 ≤ (g x - g y) * (h x - h y) := by
    rcases le_total x y with hxy | hyx
    · have hgxy : g x ≤ g y := hgm hxy
      have hhxy : h x ≤ h y := hhm hxy
      nlinarith
    · have hgxy : g y ≤ g x := hgm hyx
      have hhxy : h y ≤ h x := hhm hyx
      nlinarith
  have hid : (a * g x + b * g y) * (a * h x + b * h y) +
      a * b * ((g x - g y) * (h x - h y)) = a * (g x * h x) + b * (g y * h y) := by
    calc (a * g x + b * g y) * (a * h x + b * h y) + a * b * ((g x - g y) * (h x - h y))
        = (a + b) * (a * (g x * h x) + b * (g y * h y)) := by ring
      _ = a * (g x * h x) + b * (g y * h y) := by rw [hab, one_mul]
  have hnonneg : 0 ≤ a * b * ((g x - g y) * (h x - h y)) :=
    mul_nonneg (mul_nonneg ha hb) hmono_prod
  linarith

private lemma polyChoose_convexOn (d : ℕ) : ConvexOn ℝ Set.univ (polyChoose d) := by
  induction d with
  | zero =>
    refine ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ ?_⟩
    simp [polyChoose, smul_eq_mul, hab]
  | succ d ih =>
    have heq : polyChoose (d + 1) = fun x ↦ polyChoose d x * max (x - (d : ℝ)) 0 := by
      ext x
      exact Finset.prod_range_succ _ d
    rw [heq]
    exact convexOn_mul_of_monotone ih (convexOn_max_sub (d : ℝ)) (polyChoose_nonneg d)
      (fun _ ↦ le_max_right _ _) (polyChoose_mono d) (fun x y hxy ↦ max_le_max (by linarith) le_rfl)

private lemma polyChoose_natCast (d m : ℕ) :
    polyChoose d (m : ℝ) = (d.factorial : ℝ) * (m.choose d : ℝ) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose m d]
  induction d with
  | zero => simp [polyChoose]
  | succ d ih =>
    rw [polyChoose, Finset.prod_range_succ, ← polyChoose, ih, Nat.descFactorial_succ,
      mul_comm (m - d), Nat.cast_mul]
    congr 1
    by_cases hdm : d ≤ m
    · rw [Nat.cast_sub hdm]
      exact max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hdm))
    · have hlt : m < d := Nat.lt_of_not_ge hdm
      rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
      exact max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hlt.le))

private lemma sum_choose_ge_of_sum_ge {α : Type*} (𝒲 : Finset α) (h𝒲 : 𝒲.Nonempty)
    (m : α → ℕ) (d : ℕ) {t : ℝ} (hsum : t * (#𝒲 : ℝ) ≤ ∑ W ∈ 𝒲, (m W : ℝ)) :
    (#𝒲 : ℝ) * polyChoose d t ≤ (d.factorial : ℝ) * ∑ W ∈ 𝒲, ((m W).choose d : ℝ) := by
  have hcard_pos : (0 : ℝ) < (#𝒲 : ℝ) := Nat.cast_pos.mpr h𝒲.card_pos
  let w : α → ℝ := fun _ ↦ (#𝒲 : ℝ)⁻¹
  have hw_nonneg : ∀ W ∈ 𝒲, 0 ≤ w W := fun _ _ ↦ by positivity
  have hw_sum : ∑ W ∈ 𝒲, w W = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hjensen := (polyChoose_convexOn d).map_sum_le (p := fun W ↦ (m W : ℝ))
    hw_nonneg hw_sum (fun _ _ ↦ Set.mem_univ _)
  have havg_eq : ∑ W ∈ 𝒲, w W • (m W : ℝ) = (#𝒲 : ℝ)⁻¹ * ∑ W ∈ 𝒲, (m W : ℝ) := by
    simp [w, smul_eq_mul, ← Finset.mul_sum]
  have ht_le_avg : t ≤ ∑ W ∈ 𝒲, w W • (m W : ℝ) := by
    rw [havg_eq, mul_comm]
    exact (le_mul_inv_iff₀ hcard_pos).mpr hsum
  have hmono : polyChoose d t ≤ polyChoose d (∑ W ∈ 𝒲, w W • (m W : ℝ)) :=
    polyChoose_mono d ht_le_avg
  have hrhs_eq : ∑ W ∈ 𝒲, w W • polyChoose d (m W : ℝ) =
      (#𝒲 : ℝ)⁻¹ * ((d.factorial : ℝ) * ∑ W ∈ 𝒲, ((m W).choose d : ℝ)) := by
    simp_rw [w, smul_eq_mul, polyChoose_natCast, ← Finset.mul_sum]
  have hcomb : polyChoose d t ≤
      (#𝒲 : ℝ)⁻¹ * ((d.factorial : ℝ) * ∑ W ∈ 𝒲, ((m W).choose d : ℝ)) :=
    hmono.trans (hjensen.trans_eq hrhs_eq)
  have hmul := mul_le_mul_of_nonneg_left hcomb hcard_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul

private lemma polyChoose_ge_pow_of_ge {d : ℕ} {t b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ j ∈ Finset.range d, b ≤ t - (j : ℝ)) :
    b ^ d ≤ polyChoose d t := by
  conv_lhs => rw [← Finset.card_range d, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hb) fun j hj ↦ (ht j hj).trans (le_max_left _ _)

private lemma choose_mul_sub_eq_succ_mul_choose {n r : ℕ} (hrn : r + 1 ≤ n) :
    n.choose r * (n - r) = (r + 1) * n.choose (r + 1) := by
  have hfac_pos : 0 < (r + 1).factorial * (n - (r + 1)).factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
  have hnr : n - r = (n - (r + 1)) + 1 := by omega
  calc n.choose r * (n - r) * ((r + 1).factorial * (n - (r + 1)).factorial)
      = n.choose r * (r + 1).factorial * ((n - r) * (n - (r + 1)).factorial) := by ring
    _ = n.choose r * ((r + 1) * r.factorial) * (n - r).factorial := by
          rw [Nat.factorial_succ r, hnr, Nat.factorial_succ (n - (r + 1)), ← hnr]
    _ = (r + 1) * (n.choose r * r.factorial * (n - r).factorial) := by ring
    _ = (r + 1) * n.factorial := by rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = (r + 1) * (n.choose (r + 1) * (r + 1).factorial * (n - (r + 1)).factorial) := by
          rw [Nat.choose_mul_factorial_mul_factorial hrn]
    _ = (r + 1) * n.choose (r + 1) * ((r + 1).factorial * (n - (r + 1)).factorial) := by ring

private lemma choose_stem_identity {n r k : ℕ} (hkr : k ≤ r) (hrn : r + 1 ≤ n) :
    n.choose (r - k) * (n - (r - k)).choose (k + 1) =
      n.choose (r + 1) * (r + 1).choose (k + 1) := by
  have hfac_pos : 0 < (r - k).factorial * (k + 1).factorial * (n - (r + 1)).factorial := by
    positivity
  refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
  have hsub1 : n - (r - k) - (k + 1) = n - (r + 1) := by omega
  have hsub2 : r + 1 - (k + 1) = r - k := by omega
  calc n.choose (r - k) * (n - (r - k)).choose (k + 1) *
        ((r - k).factorial * (k + 1).factorial * (n - (r + 1)).factorial)
      = n.choose (r - k) * (r - k).factorial *
          ((n - (r - k)).choose (k + 1) * (k + 1).factorial *
            (n - (r - k) - (k + 1)).factorial) := by rw [hsub1]; ring
    _ = n.choose (r - k) * (r - k).factorial * (n - (r - k)).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    _ = n.choose (r + 1) * (r + 1).factorial * (n - (r + 1)).factorial :=
          (Nat.choose_mul_factorial_mul_factorial hrn).symm
    _ = n.choose (r + 1) * (n - (r + 1)).factorial * (r + 1).factorial := by ring
    _ = n.choose (r + 1) * (n - (r + 1)).factorial *
          ((r + 1).choose (k + 1) * (k + 1).factorial * (r + 1 - (k + 1)).factorial) := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = n.choose (r + 1) * (r + 1).choose (k + 1) *
          ((r - k).factorial * (k + 1).factorial * (n - (r + 1)).factorial) := by
          rw [hsub2]; ring

private lemma choose_mul_factorial_le_pow (a b : ℕ) :
    ((a.choose b : ℝ) * (b.factorial : ℝ)) ≤ (a : ℝ) ^ b := by
  rw [← Nat.cast_mul, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact_mod_cast Nat.descFactorial_le_pow a b

private lemma choose_ge_of_two_mul_le {M d : ℕ} (hd : 2 * d ≤ M) :
    ((M : ℝ) / 2) ^ d ≤ (d.factorial : ℝ) * (M.choose d : ℝ) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hdM : d ≤ M := by omega
  have hprod : (M.descFactorial d : ℝ) = ∏ j ∈ Finset.range d, ((M : ℝ) - (j : ℝ)) := by
    clear hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
        Nat.cast_sub (by omega), mul_comm]
  rw [hprod]
  conv_lhs => rw [← Finset.card_range d, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  have hj_real : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hj.le
  have hMd_real : 2 * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd
  linarith

end BinomialConvexity

/-! ### 3. Stem-link reduction and Erdős (1964) multipartite transfer -/

section StemLink

private def stemLink {k r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : TauCeti.UniformHypergraph r U) (S : Finset U) :
    TauCeti.UniformHypergraph (k + 1) ↥(Finset.univ \ S) where
  edges := ((Finset.univ : Finset ↥(Finset.univ \ S)).powersetCard (k + 1)).filter
    fun T ↦ ∀ x ∈ T, (T.erase x).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ S ∈ G.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private lemma mem_edges_stemLink_iff {k r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : TauCeti.UniformHypergraph r U) (S : Finset U) (T : Finset ↥(Finset.univ \ S)) :
    T ∈ (stemLink (k := k) G S).edges ↔
      T.card = k + 1 ∧
        ∀ x ∈ T, (T.erase x).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ S ∈ G.edges := by
  simp only [stemLink, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

private def stemEdges {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : TauCeti.UniformHypergraph r U) (k : ℕ) (S : Finset U) : Finset (Finset U) :=
  ((Finset.univ : Finset U).powersetCard (k + 1)).filter
    fun T₀ ↦ Disjoint T₀ S ∧ ∀ x ∈ T₀, (T₀.erase x) ∪ S ∈ G.edges

private lemma card_edges_stemLink_eq_card_stemEdges {k r : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] (G : TauCeti.UniformHypergraph r U) (S : Finset U) :
    #(stemLink (k := k) G S).edges = #(stemEdges G k S) := by
  refine Finset.card_bij (fun T _ ↦ T.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
  · intro T hT
    rw [mem_edges_stemLink_iff] at hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.1]⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro u hu huS
      rcases Finset.mem_map.mp hu with ⟨y, _, rfl⟩
      exact (Finset.mem_sdiff.mp y.2).2 huS
    · intro u hu
      rcases Finset.mem_map.mp hu with ⟨y, hyT, rfl⟩
      have herase : (T.map ⟨Subtype.val, Subtype.val_injective⟩).erase y.1 =
          (T.erase y).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hzy, ⟨w, hwT, rfl⟩⟩
          exact ⟨w, ⟨fun hwy ↦ hzy (congrArg Subtype.val hwy), hwT⟩, rfl⟩
        · rintro ⟨w, ⟨hwy, hwT⟩, rfl⟩
          exact ⟨fun h ↦ hwy (Subtype.ext h), ⟨w, hwT, rfl⟩⟩
      change (T.map ⟨Subtype.val, Subtype.val_injective⟩).erase y.1 ∪ S ∈ G.edges
      rw [herase]
      exact hT.2 y hyT
  · intro T₁ _ T₂ _ hEq
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hEq
  · intro T₀ hT₀
    rw [stemEdges, Finset.mem_filter, Finset.mem_powersetCard] at hT₀
    rcases hT₀ with ⟨⟨_, hcard⟩, hdisj, hedges⟩
    have hT₀sub : ∀ u ∈ T₀, u ∈ Finset.univ \ S := fun u hu ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hdisj hu⟩
    let T : Finset ↥(Finset.univ \ S) := T₀.subtype (· ∈ Finset.univ \ S)
    have hTmap : T.map ⟨Subtype.val, Subtype.val_injective⟩ = T₀ := by
      ext u
      simp only [T, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hT₀sub u hu, hu⟩⟩
    refine ⟨T, (mem_edges_stemLink_iff G S T).mpr ⟨?_, ?_⟩, hTmap⟩
    · rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hTmap, hcard]
    · intro y hyT
      have hyT₀ : y.1 ∈ T₀ := (Finset.mem_subtype.mp hyT)
      have herase : (T.erase y).map ⟨Subtype.val, Subtype.val_injective⟩ = T₀.erase y.1 := by
        ext u
        simp only [T, Finset.mem_map, Finset.mem_erase, Finset.mem_subtype,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨w, ⟨hw_ne, hwT₀⟩, rfl⟩
          exact ⟨fun h ↦ hw_ne (Subtype.ext h), hwT₀⟩
        · rintro ⟨hu_ne, huT₀⟩
          exact ⟨⟨u, hT₀sub u huT₀⟩, ⟨fun h ↦ hu_ne (congrArg Subtype.val h), huT₀⟩, rfl⟩
      rw [herase]
      exact hedges y.1 hyT₀

private lemma sum_card_edges_stemLink {k r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : TauCeti.UniformHypergraph r U) (hkr : k ≤ r) :
    ∑ S ∈ (Finset.univ : Finset U).powersetCard (r - k), #(stemLink (k := k) G S).edges =
      ∑ W ∈ (Finset.univ : Finset U).powersetCard (r + 1),
        (#(G.induce W).edges).choose (k + 1) := by
  let X : Finset U → Finset U := fun W ↦ W.filter (fun x ↦ W.erase x ∈ G.edges)
  have hX_card : ∀ W ∈ (Finset.univ : Finset U).powersetCard (r + 1),
      #(X W) = #(G.induce W).edges := by
    intro W hW
    have hWcard : W.card = r + 1 := (Finset.mem_powersetCard.mp hW).2
    refine Finset.card_bij (fun x _ ↦ W.erase x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact TauCeti.UniformHypergraph.mem_induce_edges_iff.mpr
        ⟨hx.2, Finset.erase_subset x W⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hx₁W : x₁ ∈ W := (Finset.mem_filter.mp hx₁).1
      by_contra hne
      have h1 : x₁ ∈ W.erase x₂ := Finset.mem_erase.mpr ⟨hne, hx₁W⟩
      rw [← hEq] at h1
      exact (Finset.mem_erase.mp h1).1 rfl
    · intro e he
      rw [TauCeti.UniformHypergraph.mem_induce_edges_iff] at he
      rcases he with ⟨heG, heW⟩
      have he_card : e.card = r := G.edge_card e heG
      have hsdiff_card : (W \ e).card = 1 := by
        rw [Finset.card_sdiff_of_subset heW, hWcard, he_card]
        omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hxW : x ∈ W := by
        have hx_mem : x ∈ W \ e := hx_eq ▸ Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp hx_mem).1
      have herase_eq : W.erase x = e := by
        ext y
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hyx, hyW⟩
          by_contra hye
          have hy_sdiff : y ∈ W \ e := Finset.mem_sdiff.mpr ⟨hyW, hye⟩
          rw [hx_eq, Finset.mem_singleton] at hy_sdiff
          exact hyx hy_sdiff
        · intro hye
          refine ⟨fun hyx ↦ ?_, heW hye⟩
          have hx_mem : x ∈ W \ e := hx_eq ▸ Finset.mem_singleton_self x
          exact (Finset.mem_sdiff.mp hx_mem).2 (hyx ▸ hye)
      refine ⟨x, Finset.mem_filter.mpr ⟨hxW, herase_eq ▸ heG⟩, herase_eq⟩
  have hLHS :
      ∑ S ∈ (Finset.univ : Finset U).powersetCard (r - k), #(stemLink (k := k) G S).edges =
        #(((Finset.univ : Finset U).powersetCard (r - k)).sigma (stemEdges G k)) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun S _ ↦ card_edges_stemLink_eq_card_stemEdges G S
  have hRHS :
      ∑ W ∈ (Finset.univ : Finset U).powersetCard (r + 1), (#(G.induce W).edges).choose (k + 1) =
        #(((Finset.univ : Finset U).powersetCard (r + 1)).sigma
          fun W ↦ (X W).powersetCard (k + 1)) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    rw [← hX_card W hW, Finset.card_powersetCard]
  rw [hLHS, hRHS]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.2⟩) ?_ ?_ ?_
  · rintro ⟨S, T₀⟩ hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
    rcases hp with ⟨⟨_, hScard⟩, hT₀⟩
    rw [stemEdges, Finset.mem_filter, Finset.mem_powersetCard] at hT₀
    rcases hT₀ with ⟨⟨_, hT₀card⟩, hdisj, hedges⟩
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hT₀card⟩⟩
    · rw [Finset.card_union_of_disjoint hdisj.symm, hScard, hT₀card]
      omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_union_right S hx, ?_⟩
      have herase : (S ∪ T₀).erase x = T₀.erase x ∪ S := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hyx, hyS | hyT₀⟩
          · exact Or.inr hyS
          · exact Or.inl ⟨hyx, hyT₀⟩
        · rintro (⟨hyx, hyT₀⟩ | hyS)
          · exact ⟨hyx, Or.inr hyT₀⟩
          · exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hx) hyS, Or.inl hyS⟩
      rw [herase]
      exact hedges x hx
  · rintro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ hEq
    have hT : T₁ = T₂ := by simpa using congrArg Sigma.snd hEq
    subst hT
    have hU : S₁ ∪ T₁ = S₂ ∪ T₁ := by simpa using congrArg Sigma.fst hEq
    rw [Finset.mem_sigma] at hp₁ hp₂
    have hdisj₁ : Disjoint T₁ S₁ := (Finset.mem_filter.mp hp₁.2).2.1
    have hdisj₂ : Disjoint T₁ S₂ := (Finset.mem_filter.mp hp₂.2).2.1
    have hS : S₁ = S₂ := by
      calc S₁ = (S₁ ∪ T₁) \ T₁ := (Finset.union_sdiff_cancel_right hdisj₁.symm).symm
        _ = (S₂ ∪ T₁) \ T₁ := by rw [hU]
        _ = S₂ := Finset.union_sdiff_cancel_right hdisj₂.symm
    subst hS
    rfl
  · rintro ⟨W, T₀⟩ hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨_, hWcard⟩, ⟨hT₀X, hT₀card⟩⟩
    have hT₀W : T₀ ⊆ W := fun x hx ↦ (Finset.mem_filter.mp (hT₀X hx)).1
    let S : Finset U := W \ T₀
    have hdisj : Disjoint T₀ S := disjoint_sdiff_self_right
    have hST₀ : S ∪ T₀ = W := Finset.sdiff_union_of_subset hT₀W
    refine ⟨⟨S, T₀⟩, ?_, by simp [hST₀]⟩
    rw [Finset.mem_sigma, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀card⟩, hdisj, fun x hx ↦ ?_⟩⟩
    · rw [Finset.card_sdiff_of_subset hT₀W, hWcard, hT₀card]
      omega
    · have herase : T₀.erase x ∪ S = W.erase x := by
        ext y
        simp only [Finset.mem_union, Finset.mem_erase, S, Finset.mem_sdiff]
        constructor
        · rintro (⟨hyx, hyT₀⟩ | ⟨hyW, _⟩)
          · exact ⟨hyx, hT₀W hyT₀⟩
          · exact ⟨fun h ↦ (h ▸ ‹y ∉ T₀›) hx, hyW⟩
        · rintro ⟨hyx, hyW⟩
          by_cases hyT₀ : y ∈ T₀
          · exact Or.inl ⟨hyx, hyT₀⟩
          · exact Or.inr ⟨hyW, hyT₀⟩
      rw [herase]
      exact (Finset.mem_filter.mp (hT₀X hx)).2

private lemma embeds_augmentation_of_stemLink_embeds {k r : ℕ} {V U : Type*}
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {H : TauCeti.UniformHypergraph k V}
    (part : V → Fin (k + 1))
    (hpart : ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → part u ≠ part v)
    {G : TauCeti.UniformHypergraph r U} {S : Finset U} (hScard : S.card = r - k)
    (hemb : (TauCeti.UniformHypergraph.completeMultipartite
      (fun _ : Fin (k + 1) ↦ max 1 (Fintype.card V))).Embeds (stemLink (k := k) G S)) :
    (augmentation H r).Embeds G := by
  classical
  let s : ℕ := max 1 (Fintype.card V)
  have hs_pos : 0 < s := by omega
  obtain ⟨φ, hφ_inj, hφ_edges⟩ :=
    (TauCeti.UniformHypergraph.embeds_completeMultipartite_iff
      (fun _ : Fin (k + 1) ↦ s) (stemLink (k := k) G S)).mp hemb
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let ιV : V → Σ _ : Fin (k + 1), Fin s := fun v ↦
    ⟨part v, (eV v).castLE (le_max_right 1 (Fintype.card V))⟩
  have hιV_inj : Function.Injective ιV := fun v₁ v₂ h ↦ by
    have h2 : ((eV v₁).castLE (le_max_right 1 (Fintype.card V))).val =
        ((eV v₂).castLE (le_max_right 1 (Fintype.card V))).val :=
      congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h).2)
    exact eV.injective (Fin.ext h2)
  let eS : Fin (r - k) ≃ ↥S := (S.equivFinOfCardEq hScard).symm
  let ψ : V ⊕ Fin (r - k) → U := fun x ↦
    match x with
    | Sum.inl v => (φ (ιV v)).1
    | Sum.inr j => (eS j).1
  have hψ_inj : Function.Injective ψ := by
    rintro (v₁ | j₁) (v₂ | j₂) h
    · exact congrArg Sum.inl (hιV_inj (hφ_inj (Subtype.ext h)))
    · exfalso
      have hv : (φ (ιV v₁)).1 ∈ Finset.univ \ S := (φ (ιV v₁)).2
      have hj : (eS j₂).1 ∈ S := (eS j₂).2
      rw [Finset.mem_sdiff] at hv
      have h' : (φ (ιV v₁)).1 = (eS j₂).1 := h
      exact hv.2 (h' ▸ hj)
    · exfalso
      have hj : (eS j₁).1 ∈ S := (eS j₁).2
      have hv : (φ (ιV v₂)).1 ∈ Finset.univ \ S := (φ (ιV v₂)).2
      rw [Finset.mem_sdiff] at hv
      have h' : (eS j₁).1 = (φ (ιV v₂)).1 := h
      exact hv.2 (h'.symm ▸ hj)
    · exact congrArg Sum.inr (eS.injective (Subtype.ext h))
  refine TauCeti.UniformHypergraph.embeds_iff.mpr ⟨ψ,
    TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hψ_inj,
      TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [mem_edges_augmentation_iff] at he
  obtain ⟨_, e₀, he₀, rfl⟩ := he
  have hpart_inj : Set.InjOn part e₀ := fun u hu v hv huv ↦ by
    by_contra hne
    exact hpart e₀ he₀ u hu v hv hne huv
  have himg_card : (e₀.image part).card = k := by
    rw [Finset.card_image_of_injOn hpart_inj, H.edge_card e₀ he₀]
  have hmiss_nonempty : (Finset.univ \ e₀.image part).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, himg_card]
    omega
  obtain ⟨i_miss, hi_miss⟩ := hmiss_nonempty
  rw [Finset.mem_sdiff] at hi_miss
  let g : (i : Fin (k + 1)) → Fin s := fun i ↦
    if h : ∃ v ∈ e₀, part v = i then (ιV (Classical.choose h)).2 else ⟨0, hs_pos⟩
  have hg_mem : ∀ v ∈ e₀, g (part v) = (ιV v).2 := fun v hv ↦ by
    dsimp only [g]
    split_ifs with hex
    · have hu := Classical.choose_spec hex
      rw [hpart_inj hu.1 hv hu.2]
    · exact absurd ⟨v, hv, rfl⟩ hex
  let T : Finset ↥(Finset.univ \ S) := Finset.univ.image (fun i : Fin (k + 1) ↦ φ ⟨i, g i⟩)
  have hT_edge : T ∈ (stemLink (k := k) G S).edges := hφ_edges g
  let x : ↥(Finset.univ \ S) := φ ⟨i_miss, g i_miss⟩
  have hxT : x ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ i_miss)
  have hstem_edge := ((mem_edges_stemLink_iff G S T).mp hT_edge).2 x hxT
  have himg_eq :
      (e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (r - k))).map ⟨Sum.inr, Sum.inr_injective⟩).image ψ =
        (T.erase x).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ S := by
    ext z
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_map, Finset.mem_erase,
      Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, T]
    constructor
    · rintro ⟨w, (⟨v, hv, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · refine Or.inl ⟨φ (ιV v), ⟨fun hxeq ↦ ?_, ⟨part v, ?_⟩⟩, rfl⟩
        · have hfst : part v = i_miss := (Sigma.ext_iff.mp (hφ_inj hxeq)).1
          exact hi_miss.2 (hfst ▸ Finset.mem_image_of_mem part hv)
        · rw [hg_mem v hv]
      · exact Or.inr (eS j).2
    · rintro (⟨y, ⟨hyx, ⟨i, hi_eq⟩⟩, rfl⟩ | hzS)
      · have hi_ne : i ≠ i_miss := fun heq ↦ hyx (by simp [x, ← hi_eq, heq])
        have himg_eq_erase : e₀.image part = Finset.univ.erase i_miss := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro j hj
            exact Finset.mem_erase.mpr ⟨fun h ↦ hi_miss.2 (h ▸ hj), Finset.mem_univ j⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ i_miss), Finset.card_univ,
              Fintype.card_fin, himg_card]
            omega
        have hi_mem : i ∈ e₀.image part := himg_eq_erase ▸ Finset.mem_erase.mpr ⟨hi_ne, mem_univ i⟩
        rcases Finset.mem_image.mp hi_mem with ⟨v, hv, rfl⟩
        refine ⟨Sum.inl v, Or.inl ⟨v, hv, rfl⟩, ?_⟩
        change (φ (ιV v)).1 = y.1
        rw [← hi_eq, hg_mem v hv]
      · refine ⟨Sum.inr (eS.symm ⟨z, hzS⟩), Or.inr ⟨eS.symm ⟨z, hzS⟩, rfl⟩, ?_⟩
        change (eS (eS.symm ⟨z, hzS⟩)).1 = z
        simp
  rwa [himg_eq]

/-- Quantitative Turán threshold for `r`-augmentations of `(k + 1)`-partite `k`-uniform
hypergraphs (`1 ≤ k`): for every `δ > 0`, there exist `R₀` and `M₀` such that whenever `k ≤ r`,
`R₀ ≤ r`, `r + 1 ≤ |U|`, `M₀ ≤ |U| - (r - k)`, and an `r`-uniform hypergraph `G` on `U` has
at least `δ * |U|.choose r` edges, `augmentation H r` embeds into `G`. -/
theorem exists_augmentation_embeds_of_card_edges_ge {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    [Finite V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (part : V → Fin (k + 1))
    (hpart : ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → part u ≠ part v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R₀ M₀ : ℕ, ∀ (r : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
      (G : TauCeti.UniformHypergraph r U),
      k ≤ r → R₀ ≤ r → r + 1 ≤ Fintype.card U → M₀ ≤ Fintype.card U - (r - k) →
      δ * ((Fintype.card U).choose r : ℝ) ≤ (#G.edges : ℝ) →
      (augmentation H r).Embeds G := by
  have : Fintype V := Fintype.ofFinite V
  let s : ℕ := max 1 (Fintype.card V)
  have hs : ∀ _ : Fin (k + 1), 0 < s := fun _ ↦ by omega
  obtain ⟨C, hC_nonneg, hErdos⟩ :=
    TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
      (k + 1) (by omega) (fun _ : Fin (k + 1) ↦ s) hs
  let P : ℕ := s ^ k
  have hP_pos : 1 ≤ P := Nat.one_le_pow k s (by omega)
  have hP_real_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hprod_P : (∏ _i : Fin ((k + 1) - 1), (s : ℝ)) = (P : ℝ) := by
    simp [P, Finset.prod_const]
  let c₀ : ℝ := (δ / 4) ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  let R₀ : ℕ := max k ⌈2 * (k : ℝ) / δ⌉₊
  let M₀ : ℕ := max (2 * (k + 1)) (⌈(C / c₀ + 1) ^ P⌉₊ + 1)
  refine ⟨R₀, M₀, fun r {U} _ _ G hkr hRr hrU hMU hGedges ↦ ?_⟩
  set n : ℕ := Fintype.card U
  set M : ℕ := n - (r - k)
  let 𝒲 : Finset (Finset U) := (Finset.univ : Finset U).powersetCard (r + 1)
  have h𝒲_card : #𝒲 = n.choose (r + 1) := by simp [𝒲, n]
  have h𝒲_ne : 𝒲.Nonempty := by
    rw [← Finset.card_pos, h𝒲_card]
    exact Nat.choose_pos hrU
  let m : Finset U → ℕ := fun W ↦ #(G.induce W).edges
  have hsum_m : ∑ W ∈ 𝒲, m W = #G.edges * (n - r) := by
    have h := G.sum_card_edges_induce_powersetCard (Finset.univ : Finset U)
      (m := r + 1) (by omega) (by simpa [n] using hrU)
    simpa [𝒲, m, n, Nat.choose_one_right] using h
  have hsum_m_real :
      (δ * ((r : ℝ) + 1)) * (#𝒲 : ℝ) ≤ ∑ W ∈ 𝒲, (m W : ℝ) := by
    have hid : (n.choose r : ℝ) * ((n - r : ℕ) : ℝ) = ((r : ℝ) + 1) * (n.choose (r + 1) : ℝ) := by
      exact_mod_cast choose_mul_sub_eq_succ_mul_choose hrU
    calc (δ * ((r : ℝ) + 1)) * (#𝒲 : ℝ)
        = δ * (((r : ℝ) + 1) * (n.choose (r + 1) : ℝ)) := by rw [h𝒲_card]; ring
      _ = (δ * (n.choose r : ℝ)) * ((n - r : ℕ) : ℝ) := by rw [← hid]; ring
      _ ≤ (#G.edges : ℝ) * ((n - r : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hGedges (Nat.cast_nonneg _)
      _ = ∑ W ∈ 𝒲, (m W : ℝ) := by exact_mod_cast hsum_m.symm
  have hjensen := sum_choose_ge_of_sum_ge 𝒲 h𝒲_ne m (k + 1) hsum_m_real
  have hRr_real : 2 * (k : ℝ) ≤ δ * ((r : ℝ) + 1) := by
    have hceil : 2 * (k : ℝ) / δ ≤ (R₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right k _))
    have hr_real : (R₀ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hRr
    have h2k : 2 * (k : ℝ) ≤ δ * (R₀ : ℝ) := (div_le_iff₀' hδ).mp hceil
    have hr1 : δ * (R₀ : ℝ) ≤ δ * ((r : ℝ) + 1) := by
      nlinarith
    exact h2k.trans hr1
  have hpoly_lb : ((δ / 2) * ((r : ℝ) + 1)) ^ (k + 1) ≤
      polyChoose (k + 1) (δ * ((r : ℝ) + 1)) := by
    refine polyChoose_ge_pow_of_ge (by positivity) fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hsum_stem :
      ∑ S ∈ (Finset.univ : Finset U).powersetCard (r - k), #(stemLink (k := k) G S).edges =
        ∑ W ∈ 𝒲, (m W).choose (k + 1) :=
    sum_card_edges_stemLink G hkr
  let 𝒮 : Finset (Finset U) := (Finset.univ : Finset U).powersetCard (r - k)
  have h𝒮_card : #𝒮 = n.choose (r - k) := by simp [𝒮, n]
  have h𝒮_ne : 𝒮.Nonempty := by
    rw [← Finset.card_pos, h𝒮_card]
    exact Nat.choose_pos (Nat.le_trans (Nat.sub_le r k) (Nat.le_of_succ_le hrU))
  have hstem_id :
      (n.choose (r - k) : ℝ) * (M.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) =
        (n.choose (r + 1) : ℝ) * ((r + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) := by
    exact_mod_cast congrArg (· * (k + 1).factorial) (choose_stem_identity hkr hrU)
  have hdesc_le :
      ((r + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) ≤ ((r : ℝ) + 1) ^ (k + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using choose_mul_factorial_le_pow (r + 1) (k + 1)
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  have havg_stem_mul :
      (#𝒮 : ℝ) * ((M.choose (k + 1) : ℝ) * (δ / 2) ^ (k + 1)) * ((k + 1).factorial : ℝ) ≤
        ((k + 1).factorial : ℝ) * ∑ S ∈ 𝒮, (#(stemLink (k := k) G S).edges : ℝ) := by
    calc (#𝒮 : ℝ) * ((M.choose (k + 1) : ℝ) * (δ / 2) ^ (k + 1)) * ((k + 1).factorial : ℝ)
        = ((n.choose (r - k) : ℝ) * (M.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ)) *
            (δ / 2) ^ (k + 1) := by rw [h𝒮_card]; ring
      _ = (n.choose (r + 1) : ℝ) *
            (((r + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ)) * (δ / 2) ^ (k + 1) := by
            rw [hstem_id]; ring
      _ ≤ (n.choose (r + 1) : ℝ) * ((r : ℝ) + 1) ^ (k + 1) * (δ / 2) ^ (k + 1) := by
            gcongr
      _ = (#𝒲 : ℝ) * ((δ / 2) * ((r : ℝ) + 1)) ^ (k + 1) := by
            rw [h𝒲_card, mul_pow]; ring
      _ ≤ (#𝒲 : ℝ) * polyChoose (k + 1) (δ * ((r : ℝ) + 1)) := by
            gcongr
      _ ≤ ((k + 1).factorial : ℝ) * ∑ W ∈ 𝒲, ((m W).choose (k + 1) : ℝ) := hjensen
      _ = ((k + 1).factorial : ℝ) * ∑ S ∈ 𝒮, (#(stemLink (k := k) G S).edges : ℝ) := by
            congr 1
            exact_mod_cast hsum_stem.symm
  have havg_stem :
      (#𝒮 : ℝ) * ((M.choose (k + 1) : ℝ) * (δ / 2) ^ (k + 1)) ≤
        ∑ S ∈ 𝒮, (#(stemLink (k := k) G S).edges : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hfac_pos
    simpa [mul_comm ((k + 1).factorial : ℝ)] using havg_stem_mul
  have hex_stem : ∃ S ∈ 𝒮,
      (M.choose (k + 1) : ℝ) * (δ / 2) ^ (k + 1) ≤ (#(stemLink (k := k) G S).edges : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty h𝒮_ne hlt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    linarith
  obtain ⟨S, hS_mem, hS_edges⟩ := hex_stem
  have hScard : S.card = r - k := (Finset.mem_powersetCard.mp hS_mem).2
  have hM2k : 2 * (k + 1) ≤ M := (le_max_left _ _).trans hMU
  have hM_choose :
      ((M : ℝ) / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ (M.choose (k + 1) : ℝ) :=
    (div_le_iff₀' hfac_pos).mpr (choose_ge_of_two_mul_le hM2k)
  have hS_edges_lb : c₀ * (M : ℝ) ^ (k + 1) ≤ (#(stemLink (k := k) G S).edges : ℝ) := by
    have hmul : (((M : ℝ) / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (δ / 2) ^ (k + 1) ≤
        (M.choose (k + 1) : ℝ) * (δ / 2) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hM_choose (by positivity)
    have hrew : (((M : ℝ) / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (δ / 2) ^ (k + 1) =
        c₀ * (M : ℝ) ^ (k + 1) := by
      dsimp only [c₀]
      have hdiv : (δ / 2) ^ (k + 1) / 2 ^ (k + 1) = (δ / 4) ^ (k + 1) := by
        rw [← div_pow]
        ring
      calc (((M : ℝ) / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (δ / 2) ^ (k + 1)
          = ((δ / 2) ^ (k + 1) / 2 ^ (k + 1)) / ((k + 1).factorial : ℝ) * (M : ℝ) ^ (k + 1) := by
              rw [div_pow]; ring
        _ = (δ / 4) ^ (k + 1) / ((k + 1).factorial : ℝ) * (M : ℝ) ^ (k + 1) := by rw [hdiv]
    exact hrew ▸ hmul.trans hS_edges
  have hcard_comp : Fintype.card ↥(Finset.univ \ S) = M := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hScard]
  have hemb_cm :
      (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin (k + 1) ↦ s)).Embeds
        (stemLink (k := k) G S) := by
    by_contra hfree
    have hbound := hErdos (stemLink (k := k) G S) hfree
    rw [hcard_comp, hprod_P] at hbound
    have hM_pos : 0 < M := by omega
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hM_ceil : (C / c₀ + 1) ^ P ≤ (M : ℝ) := by
      have hM_ge : ⌈(C / c₀ + 1) ^ P⌉₊ ≤ M :=
        (Nat.le_succ _).trans ((le_max_right (2 * (k + 1)) _).trans hMU)
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hM_ge)
    have hrpow : C / c₀ + 1 ≤ (M : ℝ) ^ (1 / (P : ℝ)) := by
      have h := Real.rpow_le_rpow (by positivity) hM_ceil (by positivity : 0 ≤ 1 / (P : ℝ))
      rwa [← Real.rpow_natCast (C / c₀ + 1) P, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hP_real_pos.ne', Real.rpow_one] at h
    have hC_lt : C < c₀ * (M : ℝ) ^ (1 / (P : ℝ)) := by
      have hlt : C / c₀ < (M : ℝ) ^ (1 / (P : ℝ)) := by linarith
      exact ((div_lt_iff₀ hc₀_pos).mp hlt).trans_eq (mul_comm _ _)
    have hpow_pos : (0 : ℝ) < (M : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / (P : ℝ)) :=
      Real.rpow_pos_of_pos hM_real_pos _
    have hprod_lt :
        C * (M : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / (P : ℝ)) <
          (c₀ * (M : ℝ) ^ (1 / (P : ℝ))) * (M : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / (P : ℝ)) :=
      mul_lt_mul_of_pos_right hC_lt hpow_pos
    have hrhs_eq :
        (c₀ * (M : ℝ) ^ (1 / (P : ℝ))) * (M : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / (P : ℝ)) =
          c₀ * (M : ℝ) ^ (k + 1) := by
      rw [mul_assoc, ← Real.rpow_add hM_real_pos, add_sub_cancel, Real.rpow_natCast]
    rw [hrhs_eq] at hprod_lt
    linarith
  exact embeds_augmentation_of_stemLink_embeds part hpart hScard hemb_cm

end StemLink

/-! ### 4. Vanishing Turán density of hypergraph and graph augmentations -/

section TuranDensity

/-- **Vanishing Turán density of `(k + 1)`-partite hypergraph augmentations**: for every fixed
`(k + 1)`-partite `k`-uniform hypergraph `H` (meaning each vertex receives a color in
`Fin (k + 1)` such that every edge contains at most one vertex of each color), the Turán density
`π(H(r))` tends to `0` as `r → ∞`. -/
theorem tendsto_singleTuranDensity_augmentation {k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (part : V → Fin (k + 1))
    (hpart : ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → part u ≠ part v) :
    Tendsto (fun r ↦ TauCeti.UniformHypergraph.singleTuranDensity (augmentation H r))
      atTop (nhds 0) := by
  by_cases hHne : H.edges.Nonempty
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r ↦ ?_)
      exact (singleTuranDensity_augmentation_zero r).symm
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R₀, M₀, hmain⟩ :=
        exists_augmentation_embeds_of_card_edges_ge hk H part hpart (half_pos hε)
      refine ⟨max k (max R₀ M₀), fun r hr ↦ ?_⟩
      have hkr : k ≤ r := (le_max_left _ _).trans hr
      have hRr : R₀ ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
      have hMr : M₀ ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
      let n : ℕ := 2 * r + 1
      have hnot_empty :
          ¬ (augmentation H r).Embeds (TauCeti.UniformHypergraph.empty r (Fin n)) := by
        intro hemb
        obtain ⟨f, hf⟩ := (TauCeti.UniformHypergraph.embeds_iff).mp hemb
        obtain ⟨e₀, he₀⟩ := hHne
        have he_aug :
            e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
              (Finset.univ : Finset (Fin (r - k))).map ⟨Sum.inr, Sum.inr_injective⟩ ∈
              (augmentation H r).edges :=
          (mem_edges_augmentation_iff H r _).mpr ⟨hkr, e₀, he₀, rfl⟩
        have hf_hom := (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).2
        have hmem := (TauCeti.UniformHypergraph.isHom_iff.mp hf_hom) _ he_aug
        rw [TauCeti.UniformHypergraph.edges_empty] at hmem
        exact Finset.notMem_empty _ hmem
      obtain ⟨G, hGfree, hGcard⟩ :=
        TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty
      have hG_lt : (#G.edges : ℝ) < (ε / 2) * (n.choose r : ℝ) := by
        by_contra hge
        push Not at hge
        have hrn : r + 1 ≤ Fintype.card (Fin n) := by simp [n]; omega
        have hMU : M₀ ≤ Fintype.card (Fin n) - (r - k) := by simp [n]; omega
        exact hGfree (hmain r G hkr hRr hrn hMU (by simpa [n] using hge))
      have hchoose_pos : (0 : ℝ) < (n.choose r : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by simp [n]; omega))
      have hdens_le :=
        TauCeti.UniformHypergraph.singleTuranDensity_le_singleTuranNumber_div_choose
          (augmentation H r) (show r ≤ n by simp [n]; omega)
      have hdens_nonneg :=
        TauCeti.UniformHypergraph.singleTuranDensity_nonneg (augmentation H r)
      have hdiv_lt : (TauCeti.UniformHypergraph.singleTuranNumber (augmentation H r) n : ℝ) /
          (n.choose r : ℝ) < ε / 2 := by
        rw [← hGcard]
        exact (div_lt_iff₀ hchoose_pos).mpr hG_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdens_nonneg]
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hHne
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun r ↦ ?_)
    exact (singleTuranDensity_augmentation_of_edges_empty hHne r).symm

/-- Disjoint-subset partition form of the vanishing Turán density theorem: if `V` is covered by
`k + 1` pairwise disjoint subsets `parts i` each meeting every edge of `H` in at most one
vertex, then `π(H(r)) → 0` as `r → ∞`. -/
theorem tendsto_singleTuranDensity_augmentation_of_partition {k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (parts : Fin (k + 1) → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (parts i) (parts j))
    (hcover : Finset.univ.biUnion parts = Finset.univ)
    (hinter : ∀ e ∈ H.edges, ∀ i : Fin (k + 1), (e ∩ parts i).card ≤ 1) :
    Tendsto (fun r ↦ TauCeti.UniformHypergraph.singleTuranDensity (augmentation H r))
      atTop (nhds 0) := by
  obtain ⟨part, hpart⟩ :=
    (exists_partColoring_iff_partition H).mpr ⟨parts, hdisj, hcover, hinter⟩
  exact tendsto_singleTuranDensity_augmentation H part hpart

/-- **Vanishing Turán density of `3`-colorable graph augmentations**: for every fixed finite
`3`-colorable simple graph `G`, the Turán density `π(G(r))` of its `r`-augmentation tends to `0`
as `r → ∞`. -/
theorem tendsto_singleTuranDensity_graphAugmentation {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Colorable 3) :
    Tendsto (fun r ↦ TauCeti.UniformHypergraph.singleTuranDensity (graphAugmentation G r))
      atTop (nhds 0) := by
  classical
  obtain ⟨c⟩ := hG
  have hpart : ∀ e ∈ G.toUniformHypergraph.edges,
      ∀ u ∈ e, ∀ v ∈ e, u ≠ v → c u ≠ c v := by
    intro e he u hu v hv huv
    have hcl := (SimpleGraph.mem_toUniformHypergraph_edges.mp he).1
    exact c.valid (hcl hu hv huv)
  have htend := tendsto_singleTuranDensity_augmentation G.toUniformHypergraph c hpart
  simpa only [graphAugmentation_def] using htend

end TuranDensity

/-! ### 5. Hypercube concentration and the augmentation embedding remark -/

section HypercubeRemark

private lemma sum_sq_two_mul_card_sub (n : ℕ) :
    ∑ s : Finset (Fin n), (2 * (s.card : ℝ) - (n : ℝ)) ^ 2 = (n : ℝ) * (2 : ℝ) ^ n := by
  let X : Fin n → Finset (Fin n) → ℝ := fun i s ↦ if i ∈ s then 1 else -1
  have hs_sum : ∀ s : Finset (Fin n),
      2 * (s.card : ℝ) - (n : ℝ) = ∑ i : Fin n, X i s := fun s ↦ by
    have hrew : (fun i : Fin n ↦ X i s) =
        fun i : Fin n ↦ (if i ∈ s then (2 : ℝ) else 0) - 1 := by
      ext i
      by_cases hi : i ∈ s
      · simp [X, hi]; norm_num
      · simp [X, hi]
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (· ∈ s)) = s := by ext i; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hs_sum, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
  have hpair : ∀ i j : Fin n,
      ∑ s : Finset (Fin n), X i s * X j s = if i = j then (2 : ℝ) ^ n else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 : ∀ s : Finset (Fin n), X i s * X i s = 1 := fun s ↦ by
        by_cases hi : i ∈ s <;> simp [X, hi]
      simp only [↓reduceIte]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · rw [ite_eq_right hij]
      let σ : Finset (Fin n) → Finset (Fin n) := fun s ↦
        if i ∈ s then s.erase i else insert i s
      have hσ_invol : Function.Involutive σ := fun s ↦ by
        by_cases hi : i ∈ s
        · have hni : i ∉ s.erase i := Finset.notMem_erase i s
          simp [σ, hi, hni, Finset.insert_erase hi]
        · have hii : i ∈ insert i s := Finset.mem_insert_self i s
          simp [σ, hi, hii, Finset.erase_insert hi]
      let eσ : Finset (Fin n) ≃ Finset (Fin n) := ⟨σ, σ, hσ_invol, hσ_invol⟩
      have hneg : ∀ s : Finset (Fin n), X i (eσ s) * X j (eσ s) = -(X i s * X j s) := fun s ↦ by
        have hXi : X i (σ s) = -X i s := by
          by_cases hi : i ∈ s
          · simp [X, σ, hi]
          · simp [X, σ, hi]
        have hXj : X j (σ s) = X j s := by
          by_cases hi : i ∈ s
          · simp [X, σ, hi, Finset.mem_erase, Ne.symm hij]
          · simp [X, σ, hi, Finset.mem_insert, Ne.symm hij]
        change X i (σ s) * X j (σ s) = -(X i s * X j s)
        rw [hXi, hXj, neg_mul]
      have hcomp := Equiv.sum_comp eσ (fun s ↦ X i s * X j s)
      have hsum_neg : ∑ s : Finset (Fin n), X i (eσ s) * X j (eσ s) =
          -∑ s : Finset (Fin n), X i s * X j s := by
        simp_rw [hneg, Finset.sum_neg_distrib]
      linarith
  simp_rw [hpair]
  simp

private lemma exists_layer_card_ge_of_card_ge {n : ℕ} (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hn_eps : 8 / ε ≤ (n : ℝ))
    (F : Finset (Finset (Fin n))) (hF : ε * (2 : ℝ) ^ n ≤ (F.card : ℝ)) :
    ∃ r : ℕ, n ≤ 4 * r ∧ 4 * r ≤ 3 * n ∧
      (ε / 2) * (n.choose r : ℝ) ≤ ((F.filter (fun s ↦ s.card = r)).card : ℝ) := by
  let R : Finset ℕ := Finset.range (n + 1)
  let mid : Finset ℕ := R.filter (fun r ↦ n ≤ 4 * r ∧ 4 * r ≤ 3 * n)
  let tail : Finset ℕ := R.filter (fun r ↦ ¬ (n ≤ 4 * r ∧ 4 * r ≤ 3 * n))
  let F_r : ℕ → Finset (Finset (Fin n)) := fun r ↦ F.filter (fun s ↦ s.card = r)
  have hpart : F.card = ∑ r ∈ R, (F_r r).card := by
    have hdisj : (R : Set ℕ).PairwiseDisjoint F_r := fun r₁ _ r₂ _ hne ↦ by
      change Disjoint (F_r r₁) (F_r r₂)
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [Finset.mem_filter] at hs₁ hs₂
      exact hne (hs₁.2.symm.trans hs₂.2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext s
    simp only [Finset.mem_biUnion, R, Finset.mem_range, F_r, Finset.mem_filter]
    refine ⟨fun hs ↦ ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s),
      hs, rfl⟩, fun ⟨_, _, hs, _⟩ ↦ hs⟩
  have hsplit : ∑ r ∈ R, ((F_r r).card : ℝ) =
      ∑ r ∈ mid, ((F_r r).card : ℝ) + ∑ r ∈ tail, ((F_r r).card : ℝ) := by
    exact_mod_cast (Finset.sum_filter_add_sum_filter_not R
      (fun r ↦ n ≤ 4 * r ∧ 4 * r ≤ 3 * n) (fun r ↦ (F_r r).card)).symm
  have htail_choose :
      ∑ r ∈ tail, ((F_r r).card : ℝ) ≤ ∑ r ∈ tail, (n.choose r : ℝ) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hsub : F_r r ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := fun s hs ↦ by
      rw [Finset.mem_filter] at hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (by simp)
  have htail_sq :
      ((n : ℝ) ^ 2 / 4) * ∑ r ∈ tail, (n.choose r : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
    have h1 :
        ((n : ℝ) ^ 2 / 4) * ∑ r ∈ tail, (n.choose r : ℝ) ≤
          ∑ r ∈ tail, (n.choose r : ℝ) * (2 * (r : ℝ) - (n : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      simp only [tail, Finset.mem_filter] at hr
      have hnr : 4 * r < n ∨ 3 * n < 4 * r := by omega
      have hsq : (n : ℝ) ^ 2 / 4 ≤ (2 * (r : ℝ) - (n : ℝ)) ^ 2 := by
        rcases hnr with hlt | hgt
        · have hlt' : 4 * (r : ℝ) < (n : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have hgt' : 3 * (n : ℝ) < 4 * (r : ℝ) := by exact_mod_cast hgt
          nlinarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    have h2 :
        ∑ r ∈ tail, (n.choose r : ℝ) * (2 * (r : ℝ) - (n : ℝ)) ^ 2 ≤
          ∑ r ∈ R, (n.choose r : ℝ) * (2 * (r : ℝ) - (n : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ R) fun _ _ _ ↦ by positivity
    have h3 :
        ∑ r ∈ R, (n.choose r : ℝ) * (2 * (r : ℝ) - (n : ℝ)) ^ 2 =
          ∑ s : Finset (Fin n), (2 * (s.card : ℝ) - (n : ℝ)) ^ 2 := by
      have hpart_univ :
          (Finset.univ : Finset (Finset (Fin n))) =
            R.biUnion (fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r) := by
        ext s
        simp only [Finset.mem_univ, Finset.mem_biUnion, R, Finset.mem_range,
          Finset.mem_powersetCard, true_iff]
        exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s),
          Finset.subset_univ s, rfl⟩
      have hdisj_univ :
          (R : Set ℕ).PairwiseDisjoint
            (fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r) := fun r₁ _ r₂ _ hne ↦ by
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        rw [Finset.mem_powersetCard] at hs₁ hs₂
        exact hne (hs₁.2.symm.trans hs₂.2)
      conv_rhs => rw [hpart_univ, Finset.sum_biUnion hdisj_univ]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hconst :
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (2 * (s.card : ℝ) - (n : ℝ)) ^ 2 =
            ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              (2 * (r : ℝ) - (n : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [(Finset.mem_powersetCard.mp hs).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    exact h1.trans (h2.trans (h3.trans (sum_sq_two_mul_card_sub n) |>.le))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have htail_bound : ∑ r ∈ tail, ((F_r r).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ n := by
    have h4 : ∑ r ∈ tail, (n.choose r : ℝ) ≤ (4 / (n : ℝ)) * (2 : ℝ) ^ n := by
      have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 / 4 := by positivity
      have hdiv := (le_div_iff₀' hsq_pos).mpr htail_sq
      have heq : ((n : ℝ) * (2 : ℝ) ^ n) / ((n : ℝ) ^ 2 / 4) = (4 / (n : ℝ)) * (2 : ℝ) ^ n := by
        field_simp [hn_pos.ne']
      exact hdiv.trans_eq heq
    have h4n : 4 / (n : ℝ) ≤ ε / 2 := by
      have hn8 : 8 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp hn_eps
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    have hmul : (4 / (n : ℝ)) * (2 : ℝ) ^ n ≤ (ε / 2) * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right h4n (by positivity)
    exact htail_choose.trans (h4.trans hmul)
  have hmid_lb : (ε / 2) * (2 : ℝ) ^ n ≤ ∑ r ∈ mid, ((F_r r).card : ℝ) := by
    have hF' : ε * (2 : ℝ) ^ n ≤ ∑ r ∈ mid, ((F_r r).card : ℝ) +
        ∑ r ∈ tail, ((F_r r).card : ℝ) := by
      calc ε * (2 : ℝ) ^ n ≤ (F.card : ℝ) := hF
        _ = ∑ r ∈ R, ((F_r r).card : ℝ) := by exact_mod_cast hpart
        _ = ∑ r ∈ mid, ((F_r r).card : ℝ) + ∑ r ∈ tail, ((F_r r).card : ℝ) := hsplit
    linarith
  have hmid_ub : ∑ r ∈ mid, (ε / 2) * (n.choose r : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ n := by
    rw [← Finset.mul_sum]
    have hsum_le : ∑ r ∈ mid, (n.choose r : ℝ) ≤ ∑ r ∈ R, (n.choose r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ R) (fun _ _ _ ↦ by positivity)
    have hbin : ∑ r ∈ R, (n.choose r : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [hbin] at hsum_le
    exact mul_le_mul_of_nonneg_left hsum_le (half_pos hε).le
  have hmid_ne : mid.Nonempty := by
    refine ⟨n / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
  by_contra hno
  push Not at hno
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hmid_ne fun r hr ↦ hno r
    (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
  linarith

/-- **Hypercube embedding remark** (subset-family form): for every `(k + 1)`-partite
`k`-uniform hypergraph `H` and every `ε > 0`, there exists `n₀` such that for all `n ≥ n₀`,
every family `F` of at least `ε * 2 ^ n` subsets of `Fin n` contains an `r`-augmentation
`H(r)` for some `r ≥ k`. -/
theorem exists_augmentation_embeds_finset_of_card_ge {k : ℕ} {V : Type*}
    [Finite V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (part : V → Fin (k + 1))
    (hpart : ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → part u ≠ part v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ F : Finset (Finset (Fin n)),
      ε * (2 : ℝ) ^ n ≤ (F.card : ℝ) →
      ∃ r : ℕ, k ≤ r ∧ ∃ f : V ⊕ Fin (r - k) ↪ Fin n,
        ∀ e ∈ (augmentation H r).edges, e.map f ∈ F := by
  have : Fintype V := Fintype.ofFinite V
  by_cases hHne : H.edges.Nonempty
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨max 4 (max ⌈8 / ε⌉₊ (4 * Fintype.card V)), fun n hn F hF ↦ ?_⟩
      have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
      have hn_eps : 8 / ε ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
          ((le_max_right _ _).trans hn)))
      have hnV : 4 * Fintype.card V ≤ n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      obtain ⟨r, hr_lo, hr_hi, hlayer⟩ := exists_layer_card_ge_of_card_ge hn4 hε hn_eps F hF
      have hlayer_pos : 0 < (F.filter (fun s ↦ s.card = r)).card := by
        have hcho : 0 < n.choose r := Nat.choose_pos (by omega)
        have hpos_real : (0 : ℝ) < (ε / 2) * (n.choose r : ℝ) := by positivity
        exact Nat.cast_pos.mp (hpos_real.trans_le hlayer)
      obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hlayer_pos
      rw [Finset.mem_filter] at hs₀
      have hcomp_card : (Finset.univ \ s₀).card = n - r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ s₀), Finset.card_univ,
          Fintype.card_fin, hs₀.2]
      have hV_le : Fintype.card V ≤ (Finset.univ \ s₀).card := by rw [hcomp_card]; omega
      let eS : Fin (r - 0) ≃ ↥s₀ := (s₀.equivFinOfCardEq hs₀.2).symm
      let eV : V ↪ ↥(Finset.univ \ s₀) :=
        (Fintype.equivFin V).toEmbedding.trans
          ((Fin.castLEEmb hV_le).trans
            ((Finset.univ \ s₀).equivFinOfCardEq rfl).symm.toEmbedding)
      let f : V ⊕ Fin (r - 0) → Fin n := fun x ↦
        match x with
        | Sum.inl v => (eV v).1
        | Sum.inr j => (eS j).1
      have hfinj : Function.Injective f := by
        rintro (v₁ | j₁) (v₂ | j₂) h
        · exact congrArg Sum.inl (eV.injective (Subtype.ext h))
        · exfalso
          have hv := (eV v₁).2
          rw [Finset.mem_sdiff] at hv
          have h' : (eV v₁).1 = (eS j₂).1 := h
          exact hv.2 (h' ▸ (eS j₂).2)
        · exfalso
          have hv := (eV v₂).2
          rw [Finset.mem_sdiff] at hv
          have h' : (eS j₁).1 = (eV v₂).1 := h
          exact hv.2 (h'.symm ▸ (eS j₁).2)
        · exact congrArg Sum.inr (eS.injective (Subtype.ext h))
      refine ⟨r, Nat.zero_le r, ⟨f, hfinj⟩, fun e he ↦ ?_⟩
      rw [mem_edges_augmentation_iff] at he
      obtain ⟨_, e₀, he₀, rfl⟩ := he
      have he₀_empty : e₀ = ∅ := Finset.card_eq_zero.mp (H.edge_card e₀ he₀)
      have hmap_eq :
          (e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ : Finset (Fin (r - 0))).map ⟨Sum.inr, Sum.inr_injective⟩).map
            ⟨f, hfinj⟩ = s₀ := by
        ext y
        simp only [he₀_empty, Finset.map_empty, Finset.empty_union, Finset.mem_map,
          Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, exists_exists_eq_and]
        constructor
        · rintro ⟨j, rfl⟩
          exact (eS j).2
        · intro hy
          exact ⟨eS.symm ⟨y, hy⟩, by simp [f]⟩
      rw [hmap_eq]
      exact hs₀.1
    · obtain ⟨R₀, M₀, hmain⟩ :=
        exists_augmentation_embeds_of_card_edges_ge hk H part hpart (half_pos hε)
      refine ⟨max 4 (max ⌈8 / ε⌉₊ (4 * max (max R₀ M₀) (k + 1))), fun n hn F hF ↦ ?_⟩
      have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
      have hn_eps : 8 / ε ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
          ((le_max_right _ _).trans hn)))
      have hn_size : 4 * max (max R₀ M₀) (k + 1) ≤ n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      obtain ⟨r, hr_lo, hr_hi, hlayer⟩ := exists_layer_card_ge_of_card_ge hn4 hε hn_eps F hF
      let G : TauCeti.UniformHypergraph r (Fin n) :=
        { edges := F.filter (fun s ↦ s.card = r)
          edge_card := fun _ he ↦ (Finset.mem_filter.mp he).2 }
      have hkr : k ≤ r := by
        have h4k : 4 * (k + 1) ≤ n :=
          (Nat.mul_le_mul_left 4 (le_max_right _ _)).trans hn_size
        omega
      have hRr : R₀ ≤ r := by
        have h4R : 4 * R₀ ≤ n := by
          calc 4 * R₀ ≤ 4 * max R₀ M₀ := Nat.mul_le_mul_left 4 (le_max_left _ _)
            _ ≤ 4 * max (max R₀ M₀) (k + 1) := Nat.mul_le_mul_left 4 (le_max_left _ _)
            _ ≤ n := hn_size
        omega
      have hrU : r + 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
      have hMU : M₀ ≤ Fintype.card (Fin n) - (r - k) := by
        have h4M : 4 * M₀ ≤ n := by
          calc 4 * M₀ ≤ 4 * max R₀ M₀ := Nat.mul_le_mul_left 4 (le_max_right _ _)
            _ ≤ 4 * max (max R₀ M₀) (k + 1) := Nat.mul_le_mul_left 4 (le_max_left _ _)
            _ ≤ n := hn_size
        rw [Fintype.card_fin]
        omega
      have hG_edges : (ε / 2) * ((Fintype.card (Fin n)).choose r : ℝ) ≤ (#G.edges : ℝ) := by
        simpa [G] using hlayer
      have hemb := hmain r G hkr hRr hrU hMU hG_edges
      obtain ⟨g, hg⟩ := TauCeti.UniformHypergraph.embeds_iff.mp hemb
      obtain ⟨hginj, hghom⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hg
      refine ⟨r, hkr, ⟨g, hginj⟩, fun e he ↦ ?_⟩
      have he_mem := (TauCeti.UniformHypergraph.isHom_iff.mp hghom) e he
      rw [Finset.map_eq_image]
      exact (Finset.mem_filter.mp he_mem).1
  · rw [Finset.not_nonempty_iff_eq_empty] at hHne
    refine ⟨Fintype.card V, fun n hn _ _ ↦ ?_⟩
    let f₀ : V ⊕ Fin (k - k) → Fin n :=
      Sum.elim (fun v ↦ Fin.castLE hn (Fintype.equivFin V v))
        (fun j ↦ Fin.elim0 (Fin.cast (Nat.sub_self k) j))
    have hfinj₀ : Function.Injective f₀ := by
      rintro (v₁ | j₁) (v₂ | j₂) h
      · exact congrArg Sum.inl ((Fintype.equivFin V).injective (Fin.castLE_injective hn h))
      · exact Fin.elim0 (Fin.cast (Nat.sub_self k) j₂)
      · exact Fin.elim0 (Fin.cast (Nat.sub_self k) j₁)
      · exact Fin.elim0 (Fin.cast (Nat.sub_self k) j₁)
    refine ⟨k, le_rfl, ⟨f₀, hfinj₀⟩, fun e he ↦ ?_⟩
    rw [mem_edges_augmentation_iff] at he
    obtain ⟨_, e₀, he₀, _⟩ := he
    rw [hHne] at he₀
    exact absurd he₀ (Finset.notMem_empty e₀)

/-- **Hypercube embedding remark** (`Q_n` binary-vector form): for every `(k + 1)`-partite
`k`-uniform hypergraph `H` and every `ε > 0`, there exists `n₀` such that for all `n ≥ n₀`,
every binary code `C ⊆ {0, 1}^n` of cardinality at least `ε * 2 ^ n` embeds `H(r)` for some
`r ≥ k`. -/
theorem exists_augmentation_embeds_of_card_ge {k : ℕ} {V : Type*}
    [Finite V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (part : V → Fin (k + 1))
    (hpart : ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → part u ≠ part v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ C : Finset (Fin n → Bool),
      ε * (2 : ℝ) ^ n ≤ (C.card : ℝ) →
      ∃ r : ℕ, k ≤ r ∧ ∃ f : V ⊕ Fin (r - k) ↪ Fin n,
        ∀ e ∈ (augmentation H r).edges, Subcube.boolFunEquivFinset.symm (e.map f) ∈ C := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨n₀, hn₀⟩ := exists_augmentation_embeds_finset_of_card_ge H part hpart hε
  refine ⟨n₀, fun n hn C hC ↦ ?_⟩
  let F : Finset (Finset (Fin n)) := C.image Subcube.boolFunEquivFinset
  have hF_card : F.card = C.card :=
    Finset.card_image_of_injective C Subcube.boolFunEquivFinset.injective
  obtain ⟨r, hkr, f, hf⟩ := hn₀ n hn F (hF_card.symm ▸ hC)
  refine ⟨r, hkr, f, fun e he ↦ ?_⟩
  have hmem := hf e he
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨x, hxC, hxeq⟩
  have hsymm : Subcube.boolFunEquivFinset.symm (e.map f) = x :=
    Subcube.boolFunEquivFinset.symm_apply_eq.mpr hxeq.symm
  rwa [hsymm]

/-- **Hypercube embedding remark** for `3`-colorable graphs (subset-family form): for every
finite `3`-colorable simple graph `G` and every `ε > 0`, there exists `n₀` such that for all
`n ≥ n₀`, every family `F` of at least `ε * 2 ^ n` subsets of `Fin n` contains an
`r`-augmentation `G(r)` for some `r ≥ 2`. -/
theorem exists_graphAugmentation_embeds_finset_of_card_ge {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Colorable 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ F : Finset (Finset (Fin n)),
      ε * (2 : ℝ) ^ n ≤ (F.card : ℝ) →
      ∃ r : ℕ, 2 ≤ r ∧ ∃ f : V ⊕ Fin (r - 2) ↪ Fin n,
        ∀ e ∈ (graphAugmentation G r).edges, e.map f ∈ F := by
  classical
  obtain ⟨c⟩ := hG
  have hpart : ∀ e ∈ G.toUniformHypergraph.edges,
      ∀ u ∈ e, ∀ v ∈ e, u ≠ v → c u ≠ c v := by
    intro e he u hu v hv huv
    exact c.valid ((SimpleGraph.mem_toUniformHypergraph_edges.mp he).1 hu hv huv)
  obtain ⟨n₀, hn₀⟩ :=
    exists_augmentation_embeds_finset_of_card_ge G.toUniformHypergraph c hpart hε
  refine ⟨n₀, fun n hn F hF ↦ ?_⟩
  obtain ⟨r, hr2, f, hf⟩ := hn₀ n hn F hF
  exact ⟨r, hr2, f, fun e he ↦ hf e (graphAugmentation_def G r ▸ he)⟩

/-- **Hypercube embedding remark** for `3`-colorable graphs (`Q_n` binary-vector form): for every
finite `3`-colorable simple graph `G` and every `ε > 0`, there exists `n₀` such that for all
`n ≥ n₀`, every binary code `C ⊆ {0, 1}^n` of cardinality at least `ε * 2 ^ n` embeds `G(r)` for
some `r ≥ 2`. -/
theorem exists_graphAugmentation_embeds_of_card_ge {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Colorable 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ C : Finset (Fin n → Bool),
      ε * (2 : ℝ) ^ n ≤ (C.card : ℝ) →
      ∃ r : ℕ, 2 ≤ r ∧ ∃ f : V ⊕ Fin (r - 2) ↪ Fin n,
        ∀ e ∈ (graphAugmentation G r).edges, Subcube.boolFunEquivFinset.symm (e.map f) ∈ C := by
  classical
  obtain ⟨c⟩ := hG
  have hpart : ∀ e ∈ G.toUniformHypergraph.edges,
      ∀ u ∈ e, ∀ v ∈ e, u ≠ v → c u ≠ c v := by
    intro e he u hu v hv huv
    exact c.valid ((SimpleGraph.mem_toUniformHypergraph_edges.mp he).1 hu hv huv)
  obtain ⟨n₀, hn₀⟩ :=
    exists_augmentation_embeds_of_card_ge G.toUniformHypergraph c hpart hε
  refine ⟨n₀, fun n hn C hC ↦ ?_⟩
  obtain ⟨r, hr2, f, hf⟩ := hn₀ n hn C hC
  exact ⟨r, hr2, f, fun e he ↦ hf e (graphAugmentation_def G r ▸ he)⟩

end HypercubeRemark

end Papers.arxiv_2403_16319
