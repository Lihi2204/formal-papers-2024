module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v2),
   https://arxiv.org/abs/2402.03964v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_03964.BasisConstruction
public import Papers.arxiv_2402_03964.BiangularWeighing
public import Papers.arxiv_2402_03964.LatinDesigns

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Truncated MOLS Designs, Sparse APMUBs, and Unconditional Paley Type II APRMUBs

Formalizes Section 5.1 of `arXiv:2402.03964v2` under standard Lean axioms: truncated MOLS RBDs on
$d = (s - e)s$ points with $N(s) + 1$ classes, sparse APMUBs/APRMUBs and $e = 0$ MUBs, the
$P_0 = \bar{P}_0 \setminus S$ basis and three-valued $\Delta$, prime-power specializations with
count $q = N(q) + 1$, and Paley Type II real Hadamard matrices yielding unconditional APRMUBs.

## Main declarations

- `truncatedRBDOfMOLS`, `truncatedMolsRBD`, `truncatedMolsRBDFin`, `removedRowBlocks`,
  `truncatedRBDOfMOLS_eq_puncture_rbdOfMOLS`, `isUniformRBD_truncatedMolsRBDFin`,
  `exists_uniformRBD_sub_mul`, `isUniformRBD_truncatedExample`, `truncatedExample_classes_eq`.
- `le_three_halves_sqrt_sub_mul_iff`, `truncated_beta_sub_one_isBigO`, `exists_apmub_truncatedMols`,
  `exists_aprmub_truncatedMols`, `exists_muwm_truncatedMols`, `exists_mub_maxMOLS_sq`,
  `exists_realMUB_maxMOLS_sq`, `truncatedRowBasis`, `areMutuallyUnbiasedBases_truncatedRowBasis`,
  `crossInnerMagnitudes_adjoin_truncatedRowBasis`, `not_isAPMUBFamily_adjoin_truncatedRowBasis`.
- `exists_apmub_primePow_sub_mul`, `exists_aprmub_primePow_sub_mul`,
  `exists_apmub_and_aprmub_primePow_sub_mul`, `exists_aprmub_primePow_sub_one_mul`,
  `existsHadamard_paley_type_two`, `exists_aprmub_of_paley_primePow`,
  `exists_aprmub_paley_examples`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v2`), Sections 5.1 & 6:
  - Construction 3 (, L696–711), Lemma 7 (, L715–721), &
    $s = 5, e = 3$ example (L547–690): `truncatedMolsRBDFin`, `isUniformRBD_truncatedMolsRBDFin`,
    `truncatedRBDOfMOLS_eq_puncture_rbdOfMOLS`, `truncatedExample_classes_eq`.
  - Theorem 2 (, L723–755) & Remark 1 (L732–734): `exists_apmub_truncatedMols`,
    `exists_aprmub_truncatedMols`, `exists_mub_maxMOLS_sq`, `exists_realMUB_maxMOLS_sq`,
    `areMutuallyUnbiasedBases_truncatedRowBasis`, `crossInnerMagnitudes_adjoin_truncatedRowBasis`.
  - Repaired Corollary 2 (, L761–764), Corollary 3 (,
    L768–771), & Paley Type II APRMUBs (L773–774, L1149–1150): `exists_apmub_primePow_sub_mul`,
    `exists_aprmub_primePow_sub_mul`, `exists_apmub_and_aprmub_primePow_sub_mul`,
    `exists_aprmub_primePow_sub_one_mul`, `existsHadamard_paley_type_two`,
    `exists_aprmub_of_paley_primePow`, `exists_aprmub_paley_examples`.

## Formalization Notes

- Corollary 2 (, lines 761–764) writes $q + 1$, whereas $N(q) + 1 = q$
  (matching lines 131, 757, 770, and 778; counterexample in `UniformRBDRefutation.lean`,
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_03964

open Finset Matrix BlockDesign
open scoped Matrix Asymptotics

/-! ### 1. Truncated MOLS Resolvable Block Designs and Worked Order-5 Example -/

/-- Canonical row-inclusion embedding `Fin (s - e) × Fin s ↪ Fin s × Fin s`. -/
def truncatedPointEmb (s e : ℕ) : Fin (s - e) × Fin s ↪ Fin s × Fin s :=
  ⟨fun p ↦ (Fin.castLE (Nat.sub_le s e) p.1, p.2), fun _ _ h ↦
    Prod.ext (Fin.castLE_injective (Nat.sub_le s e) (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
@[simp] lemma truncatedPointEmb_apply (s e : ℕ) (p : Fin (s - e) × Fin s) :
    truncatedPointEmb s e p = (Fin.castLE (Nat.sub_le s e) p.1, p.2) := by rfl
/-- Truncates `w` Latin squares `L` of order `s` by discarding the last `e` rows. -/
def truncatedRBDOfMOLS {s w : ℕ} (e : ℕ) (L : Fin w → LatinSquare (Fin s)) :
    Fin (w + 1) → Finset (Finset (Fin (s - e) × Fin s)) :=
  Fin.cases ((Finset.univ : Finset (Fin s)).image fun j ↦
      (Finset.univ : Finset (Fin (s - e))).image fun i ↦ (i, j))
    fun k ↦ (Finset.univ : Finset (Fin s)).image fun t ↦
      (Finset.univ : Finset (Fin (s - e) × Fin s)).filter fun p ↦
        L k (Fin.castLE (Nat.sub_le s e) p.1) p.2 = t
@[simp] lemma truncatedRBDOfMOLS_zero {s w : ℕ} (e : ℕ) (L : Fin w → LatinSquare (Fin s)) :
    truncatedRBDOfMOLS e L 0 = (Finset.univ : Finset (Fin s)).image fun j ↦
      (Finset.univ : Finset (Fin (s - e))).image fun i ↦ (i, j) := by rfl
@[simp] lemma truncatedRBDOfMOLS_succ {s w : ℕ} (e : ℕ) (L : Fin w → LatinSquare (Fin s))
    (k : Fin w) : truncatedRBDOfMOLS e L k.succ = (Finset.univ : Finset (Fin s)).image fun t ↦
      (Finset.univ : Finset (Fin (s - e) × Fin s)).filter fun p ↦
        L k (Fin.castLE (Nat.sub_le s e) p.1) p.2 = t := by rfl
/-- Transport of `truncatedRBDOfMOLS e L` to `Fin ((s - e) * s)` via `finProdFinEquiv`. -/
def truncatedRBDOfMOLSFin {s w : ℕ} (e : ℕ) (L : Fin w → LatinSquare (Fin s)) :
    Fin (w + 1) → Finset (Finset (Fin ((s - e) * s))) :=
  fun l ↦ (truncatedRBDOfMOLS e L l).map finProdFinEquiv.finsetCongr.toEmbedding
lemma truncatedRBDOfMOLSFin_def {s w : ℕ} (e : ℕ) (L : Fin w → LatinSquare (Fin s)) :
    truncatedRBDOfMOLSFin e L =
      fun l ↦ (truncatedRBDOfMOLS e L l).map finProdFinEquiv.finsetCongr.toEmbedding := by rfl
/-- Truncated MOLS design on `Fin (s - e) × Fin s` with `maxMOLS s + 1` parallel classes. -/
noncomputable def truncatedMolsRBD (s e : ℕ) :
    Fin (maxMOLS s + 1) → Finset (Finset (Fin (s - e) × Fin s)) :=
  truncatedRBDOfMOLS e (exists_areMutuallyOrthogonal_maxMOLS s).choose
lemma truncatedMolsRBD_def (s e : ℕ) : truncatedMolsRBD s e =
    truncatedRBDOfMOLS e (exists_areMutuallyOrthogonal_maxMOLS s).choose := by rfl
/-- Truncated MOLS design transported to `Fin ((s - e) * s)` with `maxMOLS s + 1` classes. -/
noncomputable def truncatedMolsRBDFin (s e : ℕ) :
    Fin (maxMOLS s + 1) → Finset (Finset (Fin ((s - e) * s))) :=
  truncatedRBDOfMOLSFin e (exists_areMutuallyOrthogonal_maxMOLS s).choose
lemma truncatedMolsRBDFin_def (s e : ℕ) : truncatedMolsRBDFin s e =
    truncatedRBDOfMOLSFin e (exists_areMutuallyOrthogonal_maxMOLS s).choose := by rfl
/-- The `e` horizontal row-blocks `{i} × Fin s` (`s - e ≤ i.1`) removed from `molsRowClass s`. -/
def removedRowBlocks (s e : ℕ) : Finset (Finset (Fin s × Fin s)) :=
  ((Finset.univ : Finset (Fin s)).filter fun i ↦ s - e ≤ i.1).image fun i ↦
    (Finset.univ : Finset (Fin s)).image fun j ↦ (i, j)
lemma removedRowBlocks_def (s e : ℕ) :
    removedRowBlocks s e = ((Finset.univ : Finset (Fin s)).filter fun i ↦ s - e ≤ i.1).image
      fun i ↦ (Finset.univ : Finset (Fin s)).image fun j ↦ (i, j) := by rfl
private lemma mem_biUnion_removedRowBlocks_iff {s e : ℕ} (p : Fin s × Fin s) :
    p ∈ (removedRowBlocks s e).biUnion id ↔ s - e ≤ p.1.1 := by
  rw [Finset.mem_biUnion]; refine ⟨?_, fun hp ↦
    ⟨(Finset.univ : Finset (Fin s)).image (fun j ↦ (p.1, j)), ?_,
      Finset.mem_image_of_mem _ (Finset.mem_univ p.2)⟩⟩
  · rintro ⟨b, hb, hpb⟩; rw [removedRowBlocks_def, Finset.mem_image] at hb
    rcases hb with ⟨i, hi, rfl⟩; rcases Finset.mem_image.mp hpb with ⟨_, -, hmk⟩
    exact (Prod.mk.inj hmk).1 ▸ (Finset.mem_filter.mp hi).2
  · rw [removedRowBlocks_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hp⟩)
private def rbdSuccCoord {s w : ℕ} (L : Fin w → LatinSquare (Fin s)) :
    Fin (w + 1) → Fin s × Fin s → Fin s := Fin.cases Prod.snd fun k q ↦ L k q.1 q.2
private def truncCoord {s w : ℕ} (e : ℕ) (L : Fin w → LatinSquare (Fin s))
    (l : Fin (w + 1)) (p : Fin (s - e) × Fin s) : Fin s :=
  rbdSuccCoord L l (truncatedPointEmb s e p)
private lemma truncatedRBDOfMOLS_eq_image_filter {s w : ℕ} (e : ℕ)
    (L : Fin w → LatinSquare (Fin s)) (l : Fin (w + 1)) :
    truncatedRBDOfMOLS e L l = (Finset.univ : Finset (Fin s)).image fun t ↦
      (Finset.univ : Finset (Fin (s - e) × Fin s)).filter fun p ↦ truncCoord e L l p = t := by
  refine Fin.cases ?_ (fun _ ↦ rfl) l; rw [truncatedRBDOfMOLS_zero]
  refine Finset.image_congr fun j _ ↦ ?_; ext ⟨_, _⟩; simp [truncCoord, rbdSuccCoord, eq_comm]
private lemma rbdOfMOLS_succ_eq_image_filter {s w : ℕ} (L : Fin w → LatinSquare (Fin s))
    (l : Fin (w + 1)) : rbdOfMOLS L l.succ = (Finset.univ : Finset (Fin s)).image fun t ↦
      (Finset.univ : Finset (Fin s × Fin s)).filter fun q ↦ rbdSuccCoord L l q = t := by
  refine Fin.cases ?_ (fun k ↦ by rw [rbdOfMOLS_succ_succ, molsSymClass_def]; rfl) l
  have h1 : (0 : Fin (w + 1)).succ = (1 : Fin (w + 2)) :=
    Fin.ext (show 1 = 1 % (w + 2) from (Nat.mod_eq_of_lt (by omega)).symm)
  rw [h1, rbdOfMOLS_one, molsColClass_def]
  refine Finset.image_congr fun j _ ↦ ?_; ext ⟨_, _⟩; simp [rbdSuccCoord, eq_comm]
/-- Puncturing identity relating `truncatedRBDOfMOLS e L` to `rbdOfMOLS L` minus `e` rows. -/
theorem truncatedRBDOfMOLS_eq_puncture_rbdOfMOLS {s w e : ℕ} (hs : 0 < s) (hes : e ≤ s)
    (L : Fin w → LatinSquare (Fin s)) :
    removedRowBlocks s e ⊆ rbdOfMOLS L 0 ∧ #(removedRowBlocks s e) = e ∧
      ∀ l : Fin (w + 1), (truncatedRBDOfMOLS e L l).image (Finset.map (truncatedPointEmb s e)) =
        (rbdOfMOLS L l.succ).image fun b ↦ b \ (removedRowBlocks s e).biUnion id := by
  refine ⟨by rw [rbdOfMOLS_zero, molsRowClass_def, removedRowBlocks_def]
             exact Finset.image_subset_image (Finset.filter_subset _ _), ?_, fun l ↦ ?_⟩
  · rw [removedRowBlocks_def, Finset.card_image_of_injective _ fun i₁ i₂ hEq ↦ by
      have hm : (i₁, (⟨0, hs⟩ : Fin s)) ∈ (Finset.univ : Finset (Fin s)).image (fun j ↦ (i₂, j)) :=
        hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Finset.mem_image.mp hm with ⟨_, -, hmk⟩; exact (Prod.mk.inj hmk).1.symm]
    have hnot : ((Finset.univ : Finset (Fin s)).filter fun i ↦ ¬ s - e ≤ i.1) =
        (Finset.univ : Finset (Fin (s - e))).image (Fin.castLE (Nat.sub_le s e)) := by
      ext ⟨i, hi⟩; simp only [mem_filter, mem_univ, true_and, not_le, mem_image, Fin.ext_iff,
        Fin.val_castLE]; exact ⟨fun h ↦ ⟨⟨i, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (p := fun i : Fin s ↦ s - e ≤ i.1)
    rw [hnot, Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.sub_le s e)),
      card_univ, Fintype.card_fin, card_univ, Fintype.card_fin] at hadd; omega
  · rw [truncatedRBDOfMOLS_eq_image_filter, rbdOfMOLS_succ_eq_image_filter, image_image,
      image_image]
    refine Finset.image_congr fun t _ ↦ ?_; ext ⟨i, y⟩; dsimp only [Function.comp_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Finset.mem_map.mp h with ⟨⟨a, b⟩, hab, hmk⟩; rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hab).2⟩, ?_⟩
      rw [mem_biUnion_removedRowBlocks_iff, not_le]; exact a.2
    · rcases Finset.mem_sdiff.mp h with ⟨hfil, hnot⟩
      rw [mem_biUnion_removedRowBlocks_iff, not_le] at hnot
      have hp : truncatedPointEmb s e (⟨i.1, hnot⟩, y) = (i, y) := Prod.ext (Fin.ext rfl) rfl
      refine Finset.mem_map.mpr ⟨(⟨i.1, hnot⟩, y), Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, hp⟩
      change rbdSuccCoord L l (truncatedPointEmb s e (⟨i.1, hnot⟩, y)) = t
      rw [hp]; exact (mem_filter.mp hfil).2
private lemma bijective_fst_truncCoord {s w : ℕ} (e : ℕ) (L : Fin w → LatinSquare (Fin s))
    (l : Fin (w + 1)) :
    Function.Bijective (fun p : Fin (s - e) × Fin s ↦ (p.1, truncCoord e L l p)) := by
  refine Fin.cases Function.bijective_id (fun k ↦ Function.bijective_iff_has_inverse.mpr ?_) l
  exact ⟨fun q ↦ (q.1, (L k).ldiv (Fin.castLE (Nat.sub_le s e) q.1) q.2),
    fun ⟨_, j⟩ ↦ Prod.ext rfl ((L k).ldiv_apply _ j),
    fun ⟨_, t⟩ ↦ Prod.ext rfl ((L k).apply_ldiv _ t)⟩
private lemma injective_pair_truncCoord {s w : ℕ} (e : ℕ) {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) {l m : Fin (w + 1)} (hlm : l ≠ m) :
    Function.Injective (fun p : Fin (s - e) × Fin s ↦
      (truncCoord e L l p, truncCoord e L m p)) := by
  have hcol (k : Fin w) : Function.Injective (fun p : Fin (s - e) × Fin s ↦
      (p.2, L k (Fin.castLE (Nat.sub_le s e) p.1) p.2)) := by
    rintro ⟨_, j₁⟩ ⟨_, _⟩ hEq; rcases Prod.mk.inj hEq with ⟨rfl, hLk⟩
    exact Prod.ext (Fin.castLE_injective (Nat.sub_le s e) (((L k).col_bijective j₁).1 hLk)) rfl
  revert hlm; refine Fin.cases ?_ (fun k₁ ↦ ?_) l <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) m
  · exact fun h ↦ False.elim (h rfl)
  · exact fun _ ↦ hcol k₂
  · exact fun _ _ _ hEq ↦ hcol k₁ (Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1)
  · intro hne p₁ p₂ hEq
    have hf : Function.Injective (fun q : Fin s × Fin s ↦ (L k₁ q.1 q.2, L k₂ q.1 q.2)) :=
      LatinSquare.orthogonal_iff_injective.mp (hL fun hk ↦ hne (congrArg Fin.succ hk))
    exact (truncatedPointEmb s e).injective
      (hf (a₁ := truncatedPointEmb s e p₁) (a₂ := truncatedPointEmb s e p₂) hEq)
/-- Any `w`-MOLS(`s`) family `L` (`e < s`) induces a uniform RBD on `Fin (s - e) × Fin s`. -/
theorem isUniformRBD_truncatedRBDOfMOLS {s w e : ℕ} (hes : e < s)
    {L : Fin w → LatinSquare (Fin s)} (hL : LatinSquare.AreMutuallyOrthogonal L) :
    IsUniformRBD (s - e) s 1 (truncatedRBDOfMOLS e L) := by
  let fib (l : Fin (w + 1)) (t : Fin s) : Finset (Fin (s - e) × Fin s) :=
    Finset.univ.filter fun p ↦ truncCoord e L l p = t
  have hfib (l : Fin (w + 1)) : (∀ t, #(fib l t) = s - e) ∧ Function.Injective (fib l) := by
    let eqv := Equiv.ofBijective _ (bijective_fst_truncCoord e L l)
    have hmap (t : Fin s) : fib l t = (Finset.univ : Finset (Fin (s - e))).map
        ⟨fun i ↦ eqv.symm (i, t), fun _ _ h ↦ (Prod.mk.inj (eqv.symm.injective h)).1⟩ := by
      ext p; simp only [fib, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun ht ↦ ⟨(eqv p).1, eqv.symm_apply_eq.mpr (Prod.ext rfl ht.symm)⟩,
        fun ⟨i, hi⟩ ↦ hi ▸ (Prod.mk.inj (eqv.apply_symm_apply (i, t))).2⟩
    refine ⟨fun t ↦ by rw [hmap t, card_map, card_univ, Fintype.card_fin], fun t₁ t₂ hEq ↦ ?_⟩
    have hm : eqv.symm (⟨0, by omega⟩, t₁) ∈ fib l t₂ :=
      hEq ▸ (hmap t₁).symm ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)
    exact ((Prod.mk.inj (eqv.apply_symm_apply (⟨0, by omega⟩, t₁))).2).symm.trans
      (Finset.mem_filter.mp hm).2
  rw [isUniformRBD_iff, isGeneralRBD_iff]
  refine ⟨⟨fun l ↦ ?_, fun l m hlm b₁ hb₁ b₂ hb₂ ↦ ?_⟩, fun l ↦ ?_, fun l b hb ↦ ?_⟩
  · rw [truncatedRBDOfMOLS_eq_image_filter, isParallelClass_iff_forall]
    refine ⟨fun b hb ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_, fun p ↦ ⟨fib l (truncCoord e L l p),
      Finset.mem_image_of_mem _ (mem_univ _), by simp [fib]⟩⟩
    · rcases mem_image.mp hb with ⟨t, -, rfl⟩; exact card_pos.mp (by rw [(hfib l).1 t]; omega)
    · rcases mem_image.mp hb₁ with ⟨t₁, -, rfl⟩; rcases mem_image.mp hb₂ with ⟨t₂, -, rfl⟩
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (congrArg (fib l)
        ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2))
  · rw [truncatedRBDOfMOLS_eq_image_filter] at hb₁ hb₂
    rcases mem_image.mp hb₁ with ⟨t₁, -, rfl⟩; rcases mem_image.mp hb₂ with ⟨t₂, -, rfl⟩
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ injective_pair_truncCoord e hL hlm ?_
    rw [mem_inter, mem_filter, mem_filter] at hp₁ hp₂
    exact Prod.ext (hp₁.1.2.trans hp₂.1.2.symm) (hp₁.2.2.trans hp₂.2.2.symm)
  · rw [truncatedRBDOfMOLS_eq_image_filter, Finset.card_image_of_injective _ (hfib l).2,
      card_univ, Fintype.card_fin]
  · rw [truncatedRBDOfMOLS_eq_image_filter] at hb
    rcases mem_image.mp hb with ⟨t, -, rfl⟩; exact (hfib l).1 t
private lemma isUniformRBD_truncatedRBDOfMOLSFin {s w e : ℕ} (hes : e < s)
    {L : Fin w → LatinSquare (Fin s)} (hL : LatinSquare.AreMutuallyOrthogonal L) :
    IsUniformRBD (s - e) s 1 (truncatedRBDOfMOLSFin e L) :=
  (isUniformRBD_truncatedRBDOfMOLS hes hL).map finProdFinEquiv
/-- For `e < s`, `truncatedMolsRBD s e` is a uniform RBD on `Fin (s - e) × Fin s`. -/
theorem isUniformRBD_truncatedMolsRBD {s e : ℕ} (hes : e < s) :
    IsUniformRBD (s - e) s 1 (truncatedMolsRBD s e) :=
  isUniformRBD_truncatedRBDOfMOLS hes (exists_areMutuallyOrthogonal_maxMOLS s).choose_spec
/-- For `e < s`, `truncatedMolsRBDFin s e` is a uniform RBD on `Fin ((s - e) * s)`. -/
theorem isUniformRBD_truncatedMolsRBDFin {s e : ℕ} (hes : e < s) :
    IsUniformRBD (s - e) s 1 (truncatedMolsRBDFin s e) :=
  isUniformRBD_truncatedRBDOfMOLSFin hes (exists_areMutuallyOrthogonal_maxMOLS s).choose_spec
/-- When `e + 2 ≤ s`, `truncatedMolsRBDFin s e` resolves into `maxMOLS s + 1` distinct classes. -/
theorem isResolution_truncatedMolsRBDFin {s e : ℕ} (he2 : e + 2 ≤ s) :
    IsResolution (Finset.univ.biUnion (truncatedMolsRBDFin s e))
      (Finset.univ.image (truncatedMolsRBDFin s e)) ∧
      #(Finset.univ.image (truncatedMolsRBDFin s e)) = maxMOLS s + 1 := by
  simpa using (isUniformRBD_truncatedMolsRBDFin (s := s) (e := e) (by omega)).isResolution_biUnion
    (by omega) (by omega)
/-- Existence of a uniform RBD on `Fin ((s - e) * s)` with `maxMOLS s + 1` classes (`e < s`). -/
theorem exists_uniformRBD_sub_mul {s e : ℕ} (hes : e < s) :
    ∃ P : Fin (maxMOLS s + 1) → Finset (Finset (Fin ((s - e) * s))), IsUniformRBD (s - e) s 1 P :=
  ⟨truncatedMolsRBDFin s e, isUniformRBD_truncatedMolsRBDFin hes⟩
/-- Complete `4`-MOLS(`5`) family `(LS_1, LS_2, LS_3, LS_4)` for $s = 5, e = 3, d = 10$. -/
def truncatedExampleMOLS : Fin 4 → LatinSquare (Fin 5)
  | 0 => ⟨fun i j ↦ 4 * i + j, by decide, by decide⟩
  | 1 => ⟨fun i j ↦ 3 * i + j, by decide, by decide⟩
  | 2 => ⟨fun i j ↦ 2 * i + j, by decide, by decide⟩
  | 3 => ⟨fun i j ↦ i + j, by decide, by decide⟩
/-- Mutual orthogonality of `truncatedExampleMOLS`. -/
theorem areMutuallyOrthogonal_truncatedExampleMOLS :
    LatinSquare.AreMutuallyOrthogonal truncatedExampleMOLS := by
  intro l m hlm; fin_cases l <;> fin_cases m <;>
    first | exact False.elim (hlm rfl) | exact LatinSquare.orthogonal_iff_injective.mpr (by decide)
/-- Worked $s = 5, e = 3, d = 10$ design: `5` parallel classes of size-`2` blocks on `Fin 10`. -/
theorem isUniformRBD_truncatedExample :
    IsUniformRBD 2 5 1 (truncatedRBDOfMOLSFin 3 truncatedExampleMOLS) ∧
      IsResolution (Finset.univ.biUnion (truncatedRBDOfMOLSFin 3 truncatedExampleMOLS))
        (Finset.univ.image (truncatedRBDOfMOLSFin 3 truncatedExampleMOLS)) ∧
      #(Finset.univ.image (truncatedRBDOfMOLSFin 3 truncatedExampleMOLS)) = 5 :=
  let hu := isUniformRBD_truncatedRBDOfMOLSFin (e := 3) (by omega)
    areMutuallyOrthogonal_truncatedExampleMOLS
  let hres := hu.isResolution_biUnion (by omega) (by omega); ⟨hu, hres.1, hres.2⟩
/-- Explicit parallel classes `(P_∞, P_1, P_2, P_3, P_4)` of the $s = 5, e = 3, d = 10$ design. -/
theorem truncatedExample_classes_eq :
    truncatedRBDOfMOLSFin 3 truncatedExampleMOLS 0 = {{0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9}} ∧
    truncatedRBDOfMOLSFin 3 truncatedExampleMOLS 1 = {{0, 6}, {1, 7}, {2, 8}, {3, 9}, {4, 5}} ∧
    truncatedRBDOfMOLSFin 3 truncatedExampleMOLS 2 = {{0, 7}, {1, 8}, {2, 9}, {3, 5}, {4, 6}} ∧
    truncatedRBDOfMOLSFin 3 truncatedExampleMOLS 3 = {{0, 8}, {1, 9}, {2, 5}, {3, 6}, {4, 7}} ∧
    truncatedRBDOfMOLSFin 3 truncatedExampleMOLS 4 = {{0, 9}, {1, 5}, {2, 6}, {3, 7}, {4, 8}} := by
  decide

/-! ### 2. Sparse APMUBs, APRMUBs, and $e = 0$ MUBs from Truncated MOLS Designs -/

@[simp] lemma amubBeta_one_zero_eq (s e : ℕ) :
    amubBeta 1 s e 0 = Real.sqrt ((s : ℝ) / ((s - e : ℕ) : ℝ)) := by simp [amubBeta_def]
/-- Equivalent forms of `β = √(s / (s - e)) ≤ 2` (`0 < e`): `e ≤ (3/2) √((s-e) s) ↔ 4 e ≤ 3 s`. -/
theorem le_three_halves_sqrt_sub_mul_iff {s e : ℕ} (he_pos : 0 < e) :
    ((e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((s - e) * s : ℕ) : ℝ) ↔ 4 * e ≤ 3 * s) ∧
      ((e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((s - e) * s : ℕ) : ℝ) →
        e < s ∧ 2 ≤ s ∧ s ≤ 4 * (s - e) ∧ Real.sqrt ((s : ℝ) / ((s - e : ℕ) : ℝ)) ≤ 2) := by
  have heR : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  have hiff : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((s - e) * s : ℕ) : ℝ) ↔ 4 * e ≤ 3 * s := by
    refine ⟨fun hle ↦ ?_, fun h43 ↦ ?_⟩
    · have hd : 0 < (s - e) * s := Nat.cast_pos.mp (Real.sqrt_pos.mp (by linarith))
      have hes : e < s := by by_contra hge; rw [show s - e = 0 by omega, zero_mul] at hd; omega
      have hsq := pow_le_pow_left₀ heR.le hle 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_sub hes.le] at hsq
      exact_mod_cast (by nlinarith [show 0 < (e : ℝ) + 3 * (s : ℝ) by positivity] :
        4 * (e : ℝ) ≤ 3 * (s : ℝ))
    · have hes : e < s := by omega
      have h43R : 4 * (e : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast h43
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_sub hes.le]
        nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (s : ℝ) - 4 * (e : ℝ))
          (by positivity : 0 ≤ (e : ℝ) + 3 * (s : ℝ))])
  refine ⟨hiff, fun hle ↦ ?_⟩; have h43 := hiff.mp hle; have hes : e < s := by omega
  refine ⟨hes, by omega, by omega, ?_⟩
  rw [← amubBeta_one_zero_eq, amubBeta_le_iff_add_le_sqrt Nat.one_pos two_pos hes
    (rfl : (s - e) * s = (s - e) * (s + 0)), Nat.add_zero]; linarith
/-- Asymptotic expansion `√(s / (s - e)) - 1 = O(1 / √((s - e) * s))` as `s → ∞` for fixed `e`. -/
theorem truncated_beta_sub_one_isBigO (e : ℕ) :
    (fun s : ℕ ↦ Real.sqrt ((s : ℝ) / ((s - e : ℕ) : ℝ)) - 1) =O[Filter.atTop]
      (fun s : ℕ ↦ 1 / Real.sqrt (((s - e) * s : ℕ) : ℝ)) := by
  simpa [amubBeta_one_zero_eq] using amubBeta_sub_isBigO_inv_sqrt_d 1 e 0
/-- Arbitrary complex Hadamard matrices `H l` per class yield `maxMOLS s + 1` APMUBs. -/
theorem isAPMUBFamily_truncatedMols {s e : ℕ} (he_pos : 0 < e)
    (he_le : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((s - e) * s : ℕ) : ℝ))
    {H : Fin (maxMOLS s + 1) → Matrix (Fin (s - e)) (Fin (s - e)) ℂ} (hH : ∀ l, (H l).IsHadamard) :
    let M := basisFamilyOfRBD
      (isUniformRBD_truncatedMolsRBDFin ((le_three_halves_sqrt_sub_mul_iff he_pos).2 he_le).1) H
    IsAPMUBFamily (Real.sqrt ((s : ℝ) / ((s - e : ℕ) : ℝ))) M ∧
      HasBasisSparsity (1 - 1 / (s : ℝ)) M ∧
      crossInnerMagnitudes M = {0, 1 / ((s - e : ℕ) : ℝ)} := by
  obtain ⟨hes, hs2, -⟩ := (le_three_halves_sqrt_sub_mul_iff he_pos).2 he_le
  have hP : IsUniformRBD (s - e) (s + 0) 1 (truncatedMolsRBDFin s e) :=
    isUniformRBD_truncatedMolsRBDFin hes
  have hι : 1 < Fintype.card (Fin (maxMOLS s + 1)) := by
    rw [Fintype.card_fin]; have := one_le_maxMOLS hs2; omega
  have hapmub := isAPMUBFamily_basisFamilyOfRBD hP (Fintype.card_fin ((s - e) * s))
    (by simp) hes (by simpa using he_le) hH; rw [amubBeta_one_zero_eq] at hapmub
  exact ⟨hapmub, by simpa using hasBasisSparsity_basisFamilyOfRBD hP hH (by omega) (by omega),
    crossInnerMagnitudes_basisFamilyOfRBD_eq hP hes hι (by omega) hH⟩
/-- Existence of `maxMOLS s + 1` sparse APMUBs on `Fin ((s - e) * s)` for `0 < e ≤ (3/2) √d`. -/
theorem exists_apmub_truncatedMols {s e : ℕ} (he_pos : 0 < e)
    (he_le : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((s - e) * s : ℕ) : ℝ)) :
    ∃ M : Fin (maxMOLS s + 1) → Matrix (Fin ((s - e) * s)) (Fin ((s - e) * s)) ℂ,
      IsAPMUBFamily (Real.sqrt ((s : ℝ) / ((s - e : ℕ) : ℝ))) M ∧
      HasBasisSparsity (1 - 1 / (s : ℝ)) M ∧
      crossInnerMagnitudes M = {0, 1 / ((s - e : ℕ) : ℝ)} :=
  ⟨_, isAPMUBFamily_truncatedMols he_pos he_le fun _ ↦ isHadamard_complexFourierHadamard (s - e)⟩
/-- Arbitrary real Hadamard matrices `H l` per class yield `maxMOLS s + 1` real APRMUBs. -/
theorem isAPRMUBFamily_truncatedMols {s e : ℕ} (he_pos : 0 < e)
    (he_le : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((s - e) * s : ℕ) : ℝ))
    {H : Fin (maxMOLS s + 1) → Matrix (Fin (s - e)) (Fin (s - e)) ℝ} (hH : ∀ l, (H l).IsHadamard) :
    let M := realBasisFamilyOfRBD
      (isUniformRBD_truncatedMolsRBDFin ((le_three_halves_sqrt_sub_mul_iff he_pos).2 he_le).1) H
    IsAPRMUBFamily (Real.sqrt ((s : ℝ) / ((s - e : ℕ) : ℝ))) M ∧
      HasBasisSparsity (1 - 1 / (s : ℝ)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / ((s - e : ℕ) : ℝ)} := by
  obtain ⟨hes, hs2, -⟩ := (le_three_halves_sqrt_sub_mul_iff he_pos).2 he_le
  have hP : IsUniformRBD (s - e) (s + 0) 1 (truncatedMolsRBDFin s e) :=
    isUniformRBD_truncatedMolsRBDFin hes
  have hι : 1 < Fintype.card (Fin (maxMOLS s + 1)) := by
    rw [Fintype.card_fin]; have := one_le_maxMOLS hs2; omega
  have haprmub := isAPRMUBFamily_realBasisFamilyOfRBD hP (Fintype.card_fin ((s - e) * s))
    (by simp) hes (by simpa using he_le) hH; rw [amubBeta_one_zero_eq] at haprmub
  exact ⟨haprmub, by simpa using hasBasisSparsity_realBasisFamilyOfRBD hP hH (by omega) (by omega),
    realCrossInnerMagnitudes_realBasisFamilyOfRBD_eq hP hes hι (by omega) hH⟩
/-- Sparse APRMUBs (`maxMOLS s + 1` bases) on `Fin ((s - e) * s)` (`ExistsHadamard (s - e)`). -/
theorem exists_aprmub_truncatedMols {s e : ℕ} (he_pos : 0 < e)
    (he_le : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((s - e) * s : ℕ) : ℝ))
    (hHad : Matrix.ExistsHadamard (s - e)) :
    ∃ M : Fin (maxMOLS s + 1) → Matrix (Fin ((s - e) * s)) (Fin ((s - e) * s)) ℝ,
      IsAPRMUBFamily (Real.sqrt ((s : ℝ) / ((s - e : ℕ) : ℝ))) M ∧
      HasBasisSparsity (1 - 1 / (s : ℝ)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / ((s - e : ℕ) : ℝ)} := by
  obtain ⟨_, hH₀⟩ := (Matrix.existsHadamard_iff (s - e)).mp hHad
  exact ⟨_, isAPRMUBFamily_truncatedMols he_pos he_le fun _ ↦ hH₀⟩
/-- `maxMOLS s` MUWMs/MURWMs of weight `(s - e) ^ 2` in dimension `(s - e) * s`. -/
theorem exists_muwm_truncatedMols {s e : ℕ} (he_pos : 0 < e)
    (he_le : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((s - e) * s : ℕ) : ℝ)) :
    (∃ W : Fin (maxMOLS s) → Matrix (Fin ((s - e) * s)) (Fin ((s - e) * s)) ℂ,
      IsMUWMFamily (((s - e : ℕ) : ℝ) ^ 2) W) ∧ (Matrix.ExistsHadamard (s - e) →
      ∃ W : Fin (maxMOLS s) → Matrix (Fin ((s - e) * s)) (Fin ((s - e) * s)) ℝ,
        IsMURWMFamily (((s - e : ℕ) : ℝ) ^ 2) W) := by
  obtain ⟨hes, -⟩ := (le_three_halves_sqrt_sub_mul_iff he_pos).2 he_le
  have hd : 0 < Fintype.card (Fin ((s - e) * s)) :=
    (Fintype.card_fin ((s - e) * s)).symm ▸ Nat.mul_pos (by omega) (by omega)
  have hse : (0 : ℝ) < ((s - e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : (Fintype.card (Fin ((s - e) * s)) : ℝ) / Real.sqrt ((s : ℝ) / ((s - e : ℕ) : ℝ)) ^ 2 =
      ((s - e : ℕ) : ℝ) ^ 2 := by
    rw [Fintype.card_fin, Nat.cast_mul, Real.sq_sqrt (div_nonneg hsR.le hse.le)]
    field_simp [hse.ne', hsR.ne']
  refine ⟨?_, fun hHad ↦ ?_⟩
  · obtain ⟨M, hM, -⟩ := exists_apmub_truncatedMols he_pos he_le
    exact ⟨apmubToMUWM M, hw ▸ hM.isMUWMFamily_apmubToMUWM hd⟩
  · obtain ⟨M, hM, -⟩ := exists_aprmub_truncatedMols he_pos he_le hHad
    exact ⟨aprmubToMURWM M, hw ▸ hM.isMURWMFamily_aprmubToMURWM hd⟩
/-- At `e = 0, 0 < s`, arbitrary complex Hadamard matrices per class yield `w + 2` MUBs. -/
theorem isMUBFamily_rbdOfMOLSFin {s w : ℕ} (hs : 0 < s) {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L)
    {H : Fin (w + 2) → Matrix (Fin s) (Fin s) ℂ} (hH : ∀ l, (H l).IsHadamard) :
    let M := basisFamilyOfRBD (isExactInterRBD_rbdOfMOLSFin hs hL).isUniformRBD H
    IsMUBFamily M ∧ HasBasisSparsity (1 - 1 / (s : ℝ)) M :=
  let hu := (isExactInterRBD_rbdOfMOLSFin hs hL).isUniformRBD
  ⟨isMUBFamily_basisFamilyOfRBD hu hs hH, hasBasisSparsity_basisFamilyOfRBD hu hH hs hs⟩
/-- Existence of `maxMOLS s + 2` sparse MUBs on `Fin (s * s)` for `0 < s` (`e = 0`). -/
theorem exists_mub_maxMOLS_sq {s : ℕ} (hs : 0 < s) :
    ∃ M : Fin (maxMOLS s + 2) → Matrix (Fin (s * s)) (Fin (s * s)) ℂ,
      IsMUBFamily M ∧ HasBasisSparsity (1 - 1 / (s : ℝ)) M :=
  let ⟨_, hL⟩ := exists_areMutuallyOrthogonal_maxMOLS s
  ⟨_, isMUBFamily_rbdOfMOLSFin hs hL fun _ ↦ isHadamard_complexFourierHadamard s⟩
/-- Real counterpart of `isMUBFamily_rbdOfMOLSFin` for arbitrary real Hadamard matrices `H l`. -/
theorem isRealMUBFamily_rbdOfMOLSFin {s w : ℕ} (hs : 0 < s) {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L)
    {H : Fin (w + 2) → Matrix (Fin s) (Fin s) ℝ} (hH : ∀ l, (H l).IsHadamard) :
    let M := realBasisFamilyOfRBD (isExactInterRBD_rbdOfMOLSFin hs hL).isUniformRBD H
    IsRealMUBFamily M ∧ HasBasisSparsity (1 - 1 / (s : ℝ)) M :=
  let hu := (isExactInterRBD_rbdOfMOLSFin hs hL).isUniformRBD
  ⟨isRealMUBFamily_realBasisFamilyOfRBD hu hs hH, hasBasisSparsity_realBasisFamilyOfRBD hu hH hs hs⟩
/-- Existence of `maxMOLS s + 2` sparse real MUBs on `Fin (s * s)` under `ExistsHadamard s`. -/
theorem exists_realMUB_maxMOLS_sq {s : ℕ} (hs : 0 < s) (hHad : Matrix.ExistsHadamard s) :
    ∃ M : Fin (maxMOLS s + 2) → Matrix (Fin (s * s)) (Fin (s * s)) ℝ,
      IsRealMUBFamily M ∧ HasBasisSparsity (1 - 1 / (s : ℝ)) M := by
  obtain ⟨_, hL⟩ := exists_areMutuallyOrthogonal_maxMOLS s
  obtain ⟨_, hH₀⟩ := (Matrix.existsHadamard_iff s).mp hHad
  exact ⟨_, isRealMUBFamily_rbdOfMOLSFin hs hL fun _ ↦ hH₀⟩

/-! ### 3. Adjoining the Remaining Horizontal Class $P_0 = \bar{P}_0 \setminus S$ -/

/-- Surviving horizontal parallel class $P_0 = \bar{P}_0 \setminus S$ on `Fin (s - e) × Fin s`. -/
def truncatedRowClass (s e : ℕ) : Finset (Finset (Fin (s - e) × Fin s)) :=
  (Finset.univ : Finset (Fin (s - e))).image fun i ↦
    (Finset.univ : Finset (Fin s)).image fun j ↦ (i, j)
lemma truncatedRowClass_def (s e : ℕ) : truncatedRowClass s e =
    (Finset.univ : Finset (Fin (s - e))).image fun i ↦
      (Finset.univ : Finset (Fin s)).image fun j ↦ (i, j) := by rfl
/-- Surviving horizontal parallel class $P_0 = \bar{P}_0 \setminus S$ on `Fin ((s - e) * s)`. -/
def truncatedRowClassFin (s e : ℕ) : Finset (Finset (Fin ((s - e) * s))) :=
  (truncatedRowClass s e).map finProdFinEquiv.finsetCongr.toEmbedding
lemma truncatedRowClassFin_def (s e : ℕ) : truncatedRowClassFin s e =
    (truncatedRowClass s e).map finProdFinEquiv.finsetCongr.toEmbedding := by rfl
/-- For `e < s`, `truncatedRowClassFin s e` is a parallel class of `s - e` blocks of size `s`. -/
theorem isParallelClass_truncatedRowClassFin {s e : ℕ} (hes : e < s) :
    IsParallelClass (truncatedRowClassFin s e) ∧ #(truncatedRowClassFin s e) = s - e ∧
      ∀ b ∈ truncatedRowClassFin s e, #b = s := by
  let row (i : Fin (s - e)) : Finset (Fin (s - e) × Fin s) :=
    (Finset.univ : Finset (Fin s)).image fun j ↦ (i, j)
  have hcard (i : Fin (s - e)) : #(row i) = s := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, card_univ, Fintype.card_fin]
  have hinj : Function.Injective row := fun i₁ i₂ hEq ↦ by
    have hm : (i₁, (⟨0, by omega⟩ : Fin s)) ∈ row i₂ := hEq ▸ mem_image_of_mem _ (mem_univ _)
    rcases mem_image.mp hm with ⟨_, -, hmk⟩; exact (Prod.mk.inj hmk).1.symm
  have hpc : IsParallelClass (truncatedRowClass s e) := by
    rw [truncatedRowClass_def, isParallelClass_iff_forall]
    refine ⟨fun b hb ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_, fun ⟨i, j⟩ ↦
      ⟨row i, mem_image_of_mem _ (mem_univ i), mem_image_of_mem _ (mem_univ j)⟩⟩
    · rcases mem_image.mp hb with ⟨i, -, rfl⟩; exact card_pos.mp (by rw [hcard i]; omega)
    · rcases mem_image.mp hb₁ with ⟨i₁, -, rfl⟩; rcases mem_image.mp hb₂ with ⟨i₂, -, rfl⟩
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      rcases mem_image.mp hp₁ with ⟨_, -, rfl⟩; rcases mem_image.mp hp₂ with ⟨_, -, hmk⟩
      exact hne (congrArg row (Prod.mk.inj hmk).1.symm)
  refine ⟨hpc.map finProdFinEquiv, ?_, fun b' hb' ↦ ?_⟩
  · rw [truncatedRowClassFin_def, card_map, truncatedRowClass_def,
      Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · rw [truncatedRowClassFin_def] at hb'; rcases mem_map.mp hb' with ⟨b, hb, rfl⟩
    rcases mem_image.mp hb with ⟨i, -, rfl⟩; simpa [Equiv.finsetCongr_apply] using hcard i
/-- Blocks of `truncatedRowClassFin s e` and `truncatedMolsRBDFin s e l` intersect in 1 point. -/
theorem card_inter_truncatedRowClassFin_eq_one {s e : ℕ} (hes : e < s) (l : Fin (maxMOLS s + 1)) :
    ∀ b₁ ∈ truncatedRowClassFin s e, ∀ b₂ ∈ truncatedMolsRBDFin s e l, #(b₁ ∩ b₂) = 1 := by
  let _ := hes; let L := (exists_areMutuallyOrthogonal_maxMOLS s).choose
  intro b₁' hb₁' b₂' hb₂'; rw [truncatedRowClassFin_def] at hb₁'
  rw [truncatedMolsRBDFin_def, truncatedRBDOfMOLSFin_def] at hb₂'
  rcases mem_map.mp hb₁' with ⟨b₁, hb₁, rfl⟩; rcases mem_map.mp hb₂' with ⟨b₂, hb₂, rfl⟩
  rw [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, ← map_inter,
    card_map, truncatedRowClass_def] at *; rw [truncatedRBDOfMOLS_eq_image_filter] at hb₂
  rcases mem_image.mp hb₁ with ⟨i, -, rfl⟩; rcases mem_image.mp hb₂ with ⟨t, -, rfl⟩
  obtain ⟨q₀, hq₀, huniq⟩ := (bijective_fst_truncCoord e L l).existsUnique (i, t)
  refine Finset.card_eq_one.mpr ⟨q₀, ?_⟩
  ext p; simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter, mem_singleton]
  exact ⟨fun ⟨⟨j, hj⟩, htp⟩ ↦ hj ▸ huniq (i, j) (Prod.ext rfl (hj.symm ▸ htp)),
    fun hp ↦ hp ▸ ⟨⟨q₀.2, Prod.ext (Prod.mk.inj hq₀).1.symm rfl⟩, (Prod.mk.inj hq₀).2⟩⟩
/-- Orthonormal basis matrix on `Fin ((s - e) * s)` from `truncatedRowClassFin s e` ($P_0$). -/
noncomputable def truncatedRowBasis {s e : ℕ} (hes : e < s) (H₀ : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin ((s - e) * s)) (Fin ((s - e) * s)) ℂ :=
  basisOfParallelClass (isParallelClass_truncatedRowClassFin hes).1
    (isParallelClass_truncatedRowClassFin hes).2.2 H₀
lemma truncatedRowBasis_def {s e : ℕ} (hes : e < s) (H₀ : Matrix (Fin s) (Fin s) ℂ) :
    truncatedRowBasis hes H₀ = basisOfParallelClass (isParallelClass_truncatedRowClassFin hes).1
      (isParallelClass_truncatedRowClassFin hes).2.2 H₀ := by rfl
/-- `truncatedRowBasis hes H₀` is mutually unbiased with all `maxMOLS s + 1` truncated bases. -/
theorem areMutuallyUnbiasedBases_truncatedRowBasis {s e : ℕ} (hes : e < s)
    {H₀ : Matrix (Fin s) (Fin s) ℂ} (hH₀ : H₀.IsHadamard)
    {H : Fin (maxMOLS s + 1) → Matrix (Fin (s - e)) (Fin (s - e)) ℂ} (hH : ∀ l, (H l).IsHadamard) :
    IsComplexOrthonormalBasis (truncatedRowBasis hes H₀) ∧
      ∀ l : Fin (maxMOLS s + 1), AreMutuallyUnbiasedBases (truncatedRowBasis hes H₀)
        (basisFamilyOfRBD (isUniformRBD_truncatedMolsRBDFin hes) H l) := by
  have hs_pos : 0 < s := by omega
  have hu := isUniformRBD_truncatedMolsRBDFin hes
  refine ⟨isComplexOrthonormalBasis_basisOfParallelClass _ _ hH₀ hs_pos, fun l ↦ ?_⟩
  rw [truncatedRowBasis_def, basisFamilyOfRBD_apply]
  exact areMutuallyUnbiasedBases_basisOfParallelClass
    (isParallelClass_truncatedRowClassFin hes).1 (isParallelClass_truncatedRowClassFin hes).2.2
    (hu.isParallelClass l) (fun _ hb ↦ hu.card_block hb) hH₀ hs_pos (hH l) (by omega)
    (by rw [Fintype.card_fin, Nat.mul_comm]) (card_inter_truncatedRowClassFin_eq_one hes l)
/-- Adjoining `truncatedRowBasis hes H₀` gives three-valued `crossInnerMagnitudes` (`0 < e < s`). -/
theorem crossInnerMagnitudes_adjoin_truncatedRowBasis {s e : ℕ} (he_pos : 0 < e) (hes : e < s)
    {H₀ : Matrix (Fin s) (Fin s) ℂ} (hH₀ : H₀.IsHadamard)
    {H : Fin (maxMOLS s + 1) → Matrix (Fin (s - e)) (Fin (s - e)) ℂ} (hH : ∀ l, (H l).IsHadamard) :
    let M := basisFamilyOfRBD (isUniformRBD_truncatedMolsRBDFin hes) H
    crossInnerMagnitudes (Fin.cases (truncatedRowBasis hes H₀) M) =
      {0, 1 / Real.sqrt (((s - e) * s : ℕ) : ℝ), 1 / ((s - e : ℕ) : ℝ)} := by
  intro M; have hι : 1 < Fintype.card (Fin (maxMOLS s + 1)) := by
    rw [Fintype.card_fin]; have := one_le_maxMOLS (s := s) (by omega); omega
  have hP : IsUniformRBD (s - e) (s + 0) 1 (truncatedMolsRBDFin s e) :=
    isUniformRBD_truncatedMolsRBDFin hes
  have hmub := (areMutuallyUnbiasedBases_truncatedRowBasis hes hH₀ hH).2
  rw [Set.insert_comm, ← crossInnerMagnitudes_basisFamilyOfRBD_eq hP hes hι (by omega) hH]
  apply Set.Subset.antisymm
  · intro x hx; rcases mem_crossInnerMagnitudes_iff.mp hx with ⟨a, b, hab, i, j, rfl⟩
    revert hab; refine Fin.cases ?_ (fun l₁ ↦ ?_) a <;> refine Fin.cases ?_ (fun l₂ ↦ ?_) b
    · exact fun h ↦ False.elim (h rfl)
    · intro _; have h1 := (areMutuallyUnbiasedBases_iff.mp (hmub l₂)).2.2 i j
      rw [Fintype.card_fin] at h1; exact Set.mem_insert_iff.mpr (Or.inl h1)
    · intro _; have h1 := (areMutuallyUnbiasedBases_iff.mp (hmub l₁).symm).2.2 i j
      rw [Fintype.card_fin] at h1; exact Set.mem_insert_iff.mpr (Or.inl h1)
    · exact fun hne ↦ Set.mem_insert_of_mem _
        (mem_crossInnerMagnitudes_iff.mpr ⟨l₁, l₂, fun h ↦ hne (congrArg Fin.succ h), i, j, rfl⟩)
  · intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hxM
    · let i₀ : Fin ((s - e) * s) := ⟨0, Nat.mul_pos (by omega) (by omega)⟩
      have h1 := (areMutuallyUnbiasedBases_iff.mp (hmub 0)).2.2 i₀ i₀; rw [Fintype.card_fin] at h1
      exact mem_crossInnerMagnitudes_iff.mpr
        ⟨0, (0 : Fin (maxMOLS s + 1)).succ, (Fin.succ_ne_zero 0).symm, i₀, i₀, h1.symm⟩
    · rcases mem_crossInnerMagnitudes_iff.mp hxM with ⟨l₁, l₂, hne, i, j, rfl⟩
      exact mem_crossInnerMagnitudes_iff.mpr ⟨l₁.succ, l₂.succ, Fin.succ_inj.ne.mpr hne, i, j, rfl⟩
/-- Adjoining `truncatedRowBasis hes H₀` violates `IsAPMUBFamily β` for every `β` (`0 < e < s`). -/
theorem not_isAPMUBFamily_adjoin_truncatedRowBasis {s e : ℕ} (he_pos : 0 < e) (hes : e < s)
    {H₀ : Matrix (Fin s) (Fin s) ℂ} (hH₀ : H₀.IsHadamard)
    {H : Fin (maxMOLS s + 1) → Matrix (Fin (s - e)) (Fin (s - e)) ℂ}
    (hH : ∀ l, (H l).IsHadamard) (β : ℝ) : ¬ IsAPMUBFamily β (Fin.cases (truncatedRowBasis hes H₀)
      (basisFamilyOfRBD (isUniformRBD_truncatedMolsRBDFin hes) H)) := by
  intro hapmub; have hsub := hapmub.crossInnerMagnitudes_subset
  rw [crossInnerMagnitudes_adjoin_truncatedRowBasis he_pos hes hH₀ hH] at hsub
  have hse : (0 : ℝ) < ((s - e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ((s - e : ℕ) : ℝ) < Real.sqrt (((s - e) * s : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq hse.le]; apply Real.sqrt_lt_sqrt (sq_nonneg _)
    rw [sq]; exact_mod_cast Nat.mul_lt_mul_of_pos_left (by omega : s - e < s) (by omega)
  have hv₁ := (Set.mem_insert_iff.mp (hsub (by simp))).resolve_left
    (one_div_pos.mpr (lt_trans hse hlt)).ne'
  have hv₂ := (Set.mem_insert_iff.mp (hsub (by simp))).resolve_left (one_div_pos.mpr hse).ne'
  linarith [Set.mem_singleton_iff.mp hv₁, Set.mem_singleton_iff.mp hv₂,
    one_div_lt_one_div_of_lt hse hlt]

/-! ### 4. Prime-Power Specializations in Dimensions `(q - e) * q` and `(q - 1) * q` -/

private lemma crossInnerMagnitudes_comp_equiv {ι κ n : Type*} [Fintype n] (e : κ ≃ ι)
    (M : ι → Matrix n n ℂ) : crossInnerMagnitudes (M ∘ e) = crossInnerMagnitudes M := by
  ext x; simp only [mem_crossInnerMagnitudes_iff, Function.comp_apply]
  exact ⟨fun ⟨l, m, hlm, i, j, hx⟩ ↦ ⟨e l, e m, e.injective.ne hlm, i, j, hx⟩,
    fun ⟨l, m, hlm, i, j, hx⟩ ↦
      ⟨e.symm l, e.symm m, e.symm.injective.ne hlm, i, j, by simpa using hx⟩⟩
-- Note: `arXiv:2402.03964v2` (lines 761–764) writes `q + 1`, whereas `maxMOLS q + 1 = q`
-- (matching lines 131, 757, 770, and 778; see `UniformRBDRefutation.lean` and
-- `README.md#formalization-notes`).
/-- For prime power `q` and `0 < e ≤ (3/2) √((q - e) q)`, there exist `q` APMUBs on
`Fin ((q - e) * q)` with `β = √(q / (q - e))`, sparsity `1 - 1 / q`, and `Δ = {0, 1 / (q - e)}`. -/
theorem exists_apmub_primePow_sub_mul {q e : ℕ} (hq : IsPrimePow q) (he_pos : 0 < e)
    (he_le : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * q : ℕ) : ℝ)) :
    ∃ M : Fin q → Matrix (Fin ((q - e) * q)) (Fin ((q - e) * q)) ℂ,
      IsAPMUBFamily (Real.sqrt ((q : ℝ) / ((q - e : ℕ) : ℝ))) M ∧
      HasBasisSparsity (1 - 1 / (q : ℝ)) M ∧
      crossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)} := by
  obtain ⟨M, hapmub, hsp, hΔ⟩ := exists_apmub_truncatedMols he_pos he_le
  let eι : Fin q ≃ Fin (maxMOLS q + 1) := finCongr (by
    rw [maxMOLS_eq_sub_one_of_isPrimePow hq]; have := hq.two_le; omega)
  rw [isAPMUBFamily_iff] at hapmub; rw [hasBasisSparsity_iff] at hsp
  exact ⟨M ∘ eι, isAPMUBFamily_iff.mpr ⟨hapmub.1, hapmub.2.1, fun l ↦ hapmub.2.2.1 (eι l),
    fun l m hlm ↦ hapmub.2.2.2 (eι l) (eι m) (eι.injective.ne hlm)⟩,
    hasBasisSparsity_iff.mpr fun l ↦ hsp (eι l), (crossInnerMagnitudes_comp_equiv eι M).trans hΔ⟩
/-- Prime-power specialization: `q` APRMUBs on `Fin ((q - e) * q)` (`ExistsHadamard (q - e)`). -/
theorem exists_aprmub_primePow_sub_mul {q e : ℕ} (hq : IsPrimePow q) (he_pos : 0 < e)
    (he_le : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * q : ℕ) : ℝ))
    (hHad : Matrix.ExistsHadamard (q - e)) :
    ∃ M : Fin q → Matrix (Fin ((q - e) * q)) (Fin ((q - e) * q)) ℝ,
      IsAPRMUBFamily (Real.sqrt ((q : ℝ) / ((q - e : ℕ) : ℝ))) M ∧
      HasBasisSparsity (1 - 1 / (q : ℝ)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)} := by
  obtain ⟨M, haprmub, hsp, hΔ⟩ := exists_aprmub_truncatedMols he_pos he_le hHad
  let eι : Fin q ≃ Fin (maxMOLS q + 1) := finCongr (by
    rw [maxMOLS_eq_sub_one_of_isPrimePow hq]; have := hq.two_le; omega)
  rw [isAPRMUBFamily_iff] at haprmub; rw [hasBasisSparsity_iff] at hsp
  refine ⟨M ∘ eι, isAPRMUBFamily_iff.mpr ⟨haprmub.1, haprmub.2.1, fun l ↦ haprmub.2.2.1 (eι l),
    fun l m hlm ↦ haprmub.2.2.2 (eι l) (eι m) (eι.injective.ne hlm)⟩,
    hasBasisSparsity_iff.mpr fun l ↦ hsp (eι l), ?_⟩
  rw [← crossInnerMagnitudes_ofReal, show (fun l ↦ ((M ∘ eι) l).map Complex.ofReal) =
    (fun l ↦ (M l).map Complex.ofReal) ∘ eι from rfl, crossInnerMagnitudes_comp_equiv,
    crossInnerMagnitudes_ofReal, hΔ]
/-- Combined prime-power existence theorem: `q` complex APMUBs and (under
`Matrix.ExistsHadamard (q - e)`) `q` real APRMUBs in dimension `d = (q - e) * q`. -/
theorem exists_apmub_and_aprmub_primePow_sub_mul {q e : ℕ} (hq : IsPrimePow q) (he_pos : 0 < e)
    (he_le : (e : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * q : ℕ) : ℝ)) :
    (∃ M : Fin q → Matrix (Fin ((q - e) * q)) (Fin ((q - e) * q)) ℂ,
      IsAPMUBFamily (Real.sqrt ((q : ℝ) / ((q - e : ℕ) : ℝ))) M ∧
        HasBasisSparsity (1 - 1 / (q : ℝ)) M ∧
        crossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)}) ∧
    (Matrix.ExistsHadamard (q - e) →
      ∃ M : Fin q → Matrix (Fin ((q - e) * q)) (Fin ((q - e) * q)) ℝ,
        IsAPRMUBFamily (Real.sqrt ((q : ℝ) / ((q - e : ℕ) : ℝ))) M ∧
          HasBasisSparsity (1 - 1 / (q : ℝ)) M ∧
          realCrossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)}) :=
  ⟨exists_apmub_primePow_sub_mul hq he_pos he_le,
    exists_aprmub_primePow_sub_mul hq he_pos he_le⟩
/-- For every `2 ≤ q`, the dimension `d = (q - 1) * q` satisfies `⌈√d⌉₊ = q`. -/
theorem ceil_sqrt_sub_one_mul_eq {q : ℕ} (hq2 : 2 ≤ q) :
    Nat.ceil (Real.sqrt (((q - 1) * q : ℕ) : ℝ)) = q := by
  rw [Nat.ceil_eq_iff (by omega)]; refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (Nat.cast_nonneg (q - 1))]; refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [sq, ← Nat.cast_mul]
    exact Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  · rw [← Real.sqrt_sq (Nat.cast_nonneg q)]; refine Real.sqrt_le_sqrt ?_
    rw [sq, ← Nat.cast_mul]; exact Nat.cast_le.mpr (Nat.mul_le_mul_right q (by omega))
/-- For prime power `q` and `ExistsHadamard (q - 1)`, `q = ⌈√d⌉₊` APRMUBs exist on
`Fin ((q - 1) * q)`. -/
theorem exists_aprmub_primePow_sub_one_mul {q : ℕ} (hq : IsPrimePow q)
    (hHad : Matrix.ExistsHadamard (q - 1)) :
    ∃ M : Fin q → Matrix (Fin ((q - 1) * q)) (Fin ((q - 1) * q)) ℝ,
      IsAPRMUBFamily (Real.sqrt ((q : ℝ) / ((q - 1 : ℕ) : ℝ))) M ∧
      HasBasisSparsity (1 - 1 / (q : ℝ)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / ((q - 1 : ℕ) : ℝ)} ∧
      Nat.ceil (Real.sqrt (((q - 1) * q : ℕ) : ℝ)) = q := by
  have hq2 : 2 ≤ q := hq.two_le
  have he_le : ((1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - 1) * q : ℕ) : ℝ) :=
    (le_three_halves_sqrt_sub_mul_iff Nat.one_pos).1.mpr (by omega)
  obtain ⟨M, haprmub, hsp, hΔ⟩ := exists_aprmub_primePow_sub_mul hq Nat.one_pos he_le hHad
  exact ⟨M, haprmub, hsp, hΔ, ceil_sqrt_sub_one_mul_eq hq2⟩

/-! ### 5. Paley Type II Real Hadamard Construction and Unconditional APRMUBs -/

private lemma jacobsthal_offDiag_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) = -1 := by
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy; let e : F ≃ F :=
    { toFun := fun z ↦ (x - y) * (y - z)⁻¹ + 1, invFun := fun w ↦ y - (x - y) * (w - 1)⁻¹
      left_inv := fun z ↦ by
        dsimp only; rw [add_sub_cancel_right, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd,
          one_mul, sub_sub_cancel]
      right_inv := fun w ↦ by
        dsimp only; rw [sub_sub_cancel, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd,
          one_mul, sub_add_cancel] }
  have hpt (z : F) : quadraticChar F (x - z) * quadraticChar F (y - z) +
      (if z = y then 1 else 0) = quadraticChar F (e z) := by
    by_cases hz : z = y
    · subst hz; simp [e, map_one]
    · have hyz : y - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have hc := map_mul (quadraticChar F) (e z) ((y - z) ^ 2)
      rw [show e z * (y - z) ^ 2 = (x - z) * (y - z) by dsimp [e]; field_simp [hyz]; ring,
        map_mul, quadraticChar_sq_one' hyz, mul_one] at hc; simp [hz, hc.symm]
  have hsum : (∑ z : F, (quadraticChar F (x - z) * quadraticChar F (y - z) +
      if z = y then 1 else 0)) = ∑ z : F, quadraticChar F (e z) :=
    Finset.sum_congr rfl fun z _ ↦ hpt z
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y,
    Equiv.sum_comp e (fun w ↦ quadraticChar F w), quadraticChar_sum_zero hchar] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum; omega
private def paleyConf {F : Type*} [Field F] [Fintype F] [DecidableEq F] : Option F → Option F → ℤ
  | none, none => 0 | none, some _ => 1 | some _, none => 1
  | some x, some y => quadraticChar F (x - y)
private lemma paleyConf_props {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (hneg1 : quadraticChar F (-1) = 1) :
    (∀ a b : Option F, paleyConf (F := F) a b = paleyConf b a) ∧
    (∀ a : Option F, paleyConf (F := F) a a = 0) ∧
    (∀ a b : Option F, a ≠ b → paleyConf (F := F) a b = 1 ∨ paleyConf (F := F) a b = -1) ∧
    ∀ a b : Option F, ∑ c : Option F, paleyConf (F := F) a c * paleyConf b c =
      if a = b then (Fintype.card F : ℤ) else 0 := by
  have hQ_symm (x y : F) : quadraticChar F (x - y) = quadraticChar F (y - x) := by
    rw [show x - y = (-1) * (y - x) by ring, map_mul, hneg1, one_mul]
  have hQ_sum (x : F) : ∑ z : F, quadraticChar F (x - z) = 0 := by
    simpa using (Equiv.sum_comp (Equiv.subLeft x) (fun a ↦ quadraticChar F a)).trans
      (quadraticChar_sum_zero hchar)
  refine ⟨by rintro (_ | x) (_ | y) <;> simp [paleyConf, hQ_symm],
    by rintro (_ | x) <;> simp [paleyConf], ?_, ?_⟩
  · rintro (_ | x) (_ | y) hne <;> first | exact False.elim (hne rfl) | exact Or.inl rfl |
      exact quadraticChar_dichotomy (sub_ne_zero.mpr fun h ↦ hne (congrArg some h))
  · rintro (_ | x) (_ | y)
    · simp [Fintype.sum_option, paleyConf]
    · rw [Fintype.sum_option]; dsimp only [paleyConf]
      simp only [reduceCtorEq, ↓reduceIte, zero_mul, one_mul, zero_add]; exact hQ_sum y
    · rw [Fintype.sum_option]; dsimp only [paleyConf]
      simp only [reduceCtorEq, ↓reduceIte, mul_zero, mul_one, zero_add]; exact hQ_sum x
    · rw [Fintype.sum_option]; by_cases hxy : x = y
      · subst hxy; simp only [paleyConf, mul_one, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (mem_univ x), sub_self, quadraticChar_zero, mul_zero,
          zero_add]; have hsq1 : ∀ z ∈ (Finset.univ : Finset F).erase x,
            quadraticChar F (x - z) * quadraticChar F (x - z) = 1 := fun z hz ↦ by
          rw [← sq]; exact quadraticChar_sq_one (sub_ne_zero.mpr (ne_of_mem_erase hz).symm)
        rw [Finset.sum_congr rfl hsq1, sum_const, card_erase_of_mem (mem_univ x), card_univ,
          nsmul_eq_mul, mul_one]; have := Fintype.card_pos (α := F); omega
      · have hne : (some x : Option F) ≠ some y := fun h ↦ hxy (Option.some.inj h)
        simp only [hne, ↓reduceIte, paleyConf, mul_one]
        rw [jacobsthal_offDiag_sum hchar hxy]; omega
private def paleyBlockA (u v : Bool) : ℝ := if !u && !v then 1 else -1
private def paleyBlockB (u v : Bool) : ℝ := if u && v then -1 else 1
/-- **Paley Type II Real Hadamard Construction** (Paley 1933) of order `2 * (m + 1)`. -/
theorem existsHadamard_paley_type_two {m : ℕ} (hm : IsPrimePow m) (hmod : m % 4 = 1) :
    Matrix.ExistsHadamard (2 * (m + 1)) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hm; have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k; let _ : Fintype F := Fintype.ofFinite F; classical
  have hcardF : Fintype.card F = p ^ k :=
    (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card p k hk.ne')
  have hchar : ringChar F ≠ 2 := fun hc ↦ by
    have heven := FiniteField.even_card_of_char_two hc; rw [hcardF] at heven; omega
  have hneg1 : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by rw [hcardF]; omega))
  obtain ⟨hCsym, hCdiag, hCoff, hCorth⟩ := paleyConf_props (F := F) hchar hneg1
  let δ (a b : Option F) : ℝ := if a = b then 1 else 0
  let H : Matrix (Option F × Bool) (Option F × Bool) ℝ := Matrix.of fun au bv ↦
    if au.1 = bv.1 then paleyBlockA au.2 bv.2 else (paleyConf au.1 bv.1 : ℝ) * paleyBlockB au.2 bv.2
  have hH_eq (a b : Option F) (u v : Bool) :
      H (a, u) (b, v) = δ a b * paleyBlockA u v + (paleyConf a b : ℝ) * paleyBlockB u v := by
    by_cases hab : a = b <;> simp [H, δ, hab, hCdiag]
  have hAA (u v : Bool) : ∑ w, paleyBlockA u w * paleyBlockA v w = if u = v then 2 else 0 := by
    cases u <;> cases v <;> norm_num [paleyBlockA]
  have hBB (u v : Bool) : ∑ w, paleyBlockB u w * paleyBlockB v w = if u = v then 2 else 0 := by
    cases u <;> cases v <;> norm_num [paleyBlockB]
  have hAB (u v : Bool) : (∑ w, paleyBlockA u w * paleyBlockB v w) +
      (∑ w, paleyBlockB u w * paleyBlockA v w) = 0 := by
    cases u <;> cases v <;> norm_num [paleyBlockA, paleyBlockB]
  have hentry : ∀ au bv : Option F × Bool, H au bv ∈ unitary ℝ := by
    rintro ⟨a, u⟩ ⟨b, v⟩; rw [Unitary.mem_iff_eq_one_or_eq_neg_one]; dsimp [H]; by_cases hab : a = b
    · simp only [hab, ↓reduceIte]; cases u <;> cases v <;> simp [paleyBlockA]
    · simp only [hab, ↓reduceIte]
      rcases hCoff a b hab with h1 | h1 <;> (cases u <;> cases v <;> simp [h1, paleyBlockB])
  have hmul : H * Hᴴ = (Fintype.card (Option F × Bool) : ℝ) •
      (1 : Matrix (Option F × Bool) (Option F × Bool) ℝ) := by
    ext ⟨a, u⟩ ⟨b, v⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner (c : Option F) : (∑ w : Bool, H (a, u) (c, w) * (Hᴴ) (c, w) (b, v)) =
        δ a c * δ b c * (∑ w, paleyBlockA u w * paleyBlockA v w) +
        (δ a c * (paleyConf b c : ℝ) * (∑ w, paleyBlockA u w * paleyBlockB v w) +
          (paleyConf a c : ℝ) * δ b c * (∑ w, paleyBlockB u w * paleyBlockA v w)) +
        ((paleyConf a c * paleyConf b c : ℤ) : ℝ) * (∑ w, paleyBlockB u w * paleyBlockB v w) := by
      simp only [conjTranspose_apply, star_trivial, hH_eq, Int.cast_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
    have hs1 : (∑ c : Option F, δ a c * δ b c) = δ a b := by
      have : ∀ c, δ a c * δ b c = if c = a then δ a b else 0 := fun c ↦
        if hca : c = a then by subst hca; simp [δ, eq_comm] else by simp [δ, hca, Ne.symm hca]
      simp [this]
    have hs2 : (∑ c : Option F, δ a c * (paleyConf b c : ℝ)) = paleyConf a b := by
      simp [δ, hCsym b a]
    have hs3 : (∑ c : Option F, (paleyConf a c : ℝ) * δ b c) = paleyConf a b := by simp [δ]
    have hs4 : (∑ c : Option F, ((paleyConf a c * paleyConf b c : ℤ) : ℝ)) =
        if a = b then (p ^ k : ℝ) else 0 := by exact_mod_cast (hCorth a b).trans (by simp [hcardF])
    rw [hs1, hs2, hs3, hs4, ← mul_add, hAB, mul_zero, add_zero, hAA, hBB]
    by_cases hab : a = b <;> by_cases huv : u = v <;>
      simp [δ, hab, huv, Fintype.card_prod, hcardF, Prod.mk.injEq]; ring
  have hcard_tot : Fintype.card (Option F × Bool) = 2 * (p ^ k + 1) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, hcardF, Nat.mul_comm]
  exact (Matrix.existsHadamard_iff_fintype hcard_tot).mpr ⟨H,
    Matrix.IsHadamard.of_mul_conjTranspose hentry hmul ((Ne.isUnit
      (by rw [hcard_tot]; positivity : (Fintype.card (Option F × Bool) : ℝ) ≠ 0)).isRegular)⟩
/-- If `q` and `(q - 3) / 2` are prime powers `≡ 1 (mod 4)`, `ExistsHadamard (q - 1)` holds. -/
theorem existsHadamard_sub_one_of_paley_primePow {q : ℕ} (hq : IsPrimePow q) (hq_mod : q % 4 = 1)
    (hm : IsPrimePow ((q - 3) / 2)) (hm_mod : ((q - 3) / 2) % 4 = 1) :
    Matrix.ExistsHadamard (q - 1) := by
  have := hq.two_le
  exact (show 2 * ((q - 3) / 2 + 1) = q - 1 by omega) ▸ existsHadamard_paley_type_two hm hm_mod
/-- Unconditional Paley APRMUB corollary: `q = ⌈√d⌉₊` APRMUBs on `Fin ((q - 1) * q)`. -/
theorem exists_aprmub_of_paley_primePow {q : ℕ} (hq : IsPrimePow q) (hq_mod : q % 4 = 1)
    (hm : IsPrimePow ((q - 3) / 2)) (hm_mod : ((q - 3) / 2) % 4 = 1) :
    ∃ M : Fin q → Matrix (Fin ((q - 1) * q)) (Fin ((q - 1) * q)) ℝ,
      IsAPRMUBFamily (Real.sqrt ((q : ℝ) / ((q - 1 : ℕ) : ℝ))) M ∧
      HasBasisSparsity (1 - 1 / (q : ℝ)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / ((q - 1 : ℕ) : ℝ)} ∧
      Nat.ceil (Real.sqrt (((q - 1) * q : ℕ) : ℝ)) = q :=
  exists_aprmub_primePow_sub_one_mul hq
    (existsHadamard_sub_one_of_paley_primePow hq hq_mod hm hm_mod)
private lemma aprmub_spec_of_hadamard {q : ℕ} (hq : IsPrimePow q)
    (hHad : Matrix.ExistsHadamard (q - 1)) {β ε δ : ℝ}
    (hβ : Real.sqrt ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) = β) (hε : 1 - 1 / (q : ℝ) = ε)
    (hδ : 1 / ((q - 1 : ℕ) : ℝ) = δ) :
    ∃ M : Fin q → Matrix (Fin ((q - 1) * q)) (Fin ((q - 1) * q)) ℝ,
      IsAPRMUBFamily β M ∧ HasBasisSparsity ε M ∧ realCrossInnerMagnitudes M = {0, δ} := by
  obtain ⟨M, h₁, h₂, h₃, -⟩ := exists_aprmub_primePow_sub_one_mul hq hHad
  exact ⟨M, hβ ▸ h₁, hε ▸ h₂, hδ ▸ h₃⟩
/-- Unconditional APRMUB specializations at `q = 5, 13, 29, 125` (`d = 20, 156, 812, 15500`). -/
theorem exists_aprmub_paley_examples :
    (∃ M : Fin 5 → Matrix (Fin 20) (Fin 20) ℝ, IsAPRMUBFamily (Real.sqrt (5 / 4)) M ∧
      HasBasisSparsity (1 - 1 / 5) M ∧ realCrossInnerMagnitudes M = {0, 1 / 4}) ∧
    (∃ M : Fin 13 → Matrix (Fin 156) (Fin 156) ℝ, IsAPRMUBFamily (Real.sqrt (13 / 12)) M ∧
      HasBasisSparsity (1 - 1 / 13) M ∧ realCrossInnerMagnitudes M = {0, 1 / 12}) ∧
    (∃ M : Fin 29 → Matrix (Fin 812) (Fin 812) ℝ, IsAPRMUBFamily (Real.sqrt (29 / 28)) M ∧
      HasBasisSparsity (1 - 1 / 29) M ∧ realCrossInnerMagnitudes M = {0, 1 / 28}) ∧
    ∃ M : Fin 125 → Matrix (Fin 15500) (Fin 15500) ℝ, IsAPRMUBFamily (Real.sqrt (125 / 124)) M ∧
      HasBasisSparsity (1 - 1 / 125) M ∧ realCrossInnerMagnitudes M = {0, 1 / 124} := by
  have h125 : IsPrimePow 125 :=
    (show (125 : ℕ) = 5 ^ 3 by norm_num) ▸ (by decide : Nat.Prime 5).isPrimePow.pow (by decide)
  exact ⟨aprmub_spec_of_hadamard (q := 5) (by decide : Nat.Prime 5).isPrimePow
      Matrix.existsHadamard_four (by norm_num) (by norm_num) (by norm_num),
    aprmub_spec_of_hadamard (q := 13) (by decide : Nat.Prime 13).isPrimePow
      (existsHadamard_sub_one_of_paley_primePow (by decide : Nat.Prime 13).isPrimePow rfl
        (by decide : Nat.Prime 5).isPrimePow rfl) (by norm_num) (by norm_num) (by norm_num),
    aprmub_spec_of_hadamard (q := 29) (by decide : Nat.Prime 29).isPrimePow
      (existsHadamard_sub_one_of_paley_primePow (by decide : Nat.Prime 29).isPrimePow rfl
        (by decide : Nat.Prime 13).isPrimePow rfl) (by norm_num) (by norm_num) (by norm_num),
    aprmub_spec_of_hadamard (q := 125) h125 (existsHadamard_sub_one_of_paley_primePow h125 rfl
      (by decide : Nat.Prime 61).isPrimePow rfl) (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2402_03964
